//! Cost of `I24::try_from_bits_slice` (the top-byte check on foreign `u32` words) against a
//! plain copy of the same words. Rounds alternate between the two so that machine load affects
//! both alike; the report gives the median and the range in nanoseconds per element.

use std::hint::black_box;
use std::time::Instant;

use i24::I24;

const ROUNDS: usize = 15;

fn per_element_ns(len: usize, reps: usize, f: &mut dyn FnMut()) -> f64 {
    let start = Instant::now();
    for _ in 0..reps {
        f();
    }
    start.elapsed().as_secs_f64() * 1e9 / (len * reps) as f64
}

fn summary(mut samples: Vec<f64>) -> (f64, f64, f64) {
    samples.sort_by(f64::total_cmp);
    let median = samples.get(samples.len() / 2).copied().unwrap_or(f64::NAN);
    let low = samples.first().copied().unwrap_or(f64::NAN);
    let high = samples.last().copied().unwrap_or(f64::NAN);
    (median, low, high)
}

fn main() {
    println!("elements, check median [min..max] ns/elem, copy median [min..max] ns/elem");
    for len in [4_096usize, 1 << 20, 1 << 24] {
        let words: Vec<u32> = (0..len as u32).map(|i| i & 0x00FF_FFFF).collect();
        let mut dest = vec![0u32; len];
        let reps = ((1usize << 26) / len).max(1);
        let mut check = Vec::with_capacity(ROUNDS);
        let mut copy = Vec::with_capacity(ROUNDS);
        for _ in 0..ROUNDS {
            check.push(per_element_ns(len, reps, &mut || {
                black_box(I24::try_from_bits_slice(black_box(&words)).is_some());
            }));
            copy.push(per_element_ns(len, reps, &mut || {
                black_box(&mut dest).copy_from_slice(black_box(&words));
            }));
        }
        let (cm, cl, ch) = summary(check);
        let (pm, pl, ph) = summary(copy);
        println!("{len}, {cm:.4} [{cl:.4}..{ch:.4}], {pm:.4} [{pl:.4}..{ph:.4}]");
    }
}
