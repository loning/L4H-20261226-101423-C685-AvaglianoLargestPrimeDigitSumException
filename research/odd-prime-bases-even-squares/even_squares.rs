use std::time::Instant;

fn odd_prime_sieve(limit: usize) -> Vec<u64> {
    let mut prime = vec![true; limit + 1];
    let mut candidate = 2;
    while candidate * candidate <= limit {
        if prime[candidate] {
            for multiple in (candidate * candidate..=limit).step_by(candidate) {
                prime[multiple] = false;
            }
        }
        candidate += 1;
    }
    (3..=limit)
        .step_by(2)
        .filter(|&p| prime[p])
        .map(|p| p as u64)
        .collect()
}

fn digit_sum(mut number: u64, base: u64) -> u64 {
    let mut sum = 0;
    while number != 0 {
        sum += number % base;
        number /= base;
    }
    sum
}

fn main() {
    let start = Instant::now();
    let primes = odd_prime_sieve(10_000);
    let mut family = Vec::new();
    let mut pairs = 0;
    for root in (2..=10_000).step_by(2) {
        for &base in primes.iter().take_while(|&&p| p <= root) {
            pairs += 1;
            let sum = digit_sum(root * root, base);
            assert_eq!(sum % 2, 0);
            if sum == 2 {
                family.push((root, base));
            }
        }
    }
    let expected: Vec<_> = std::iter::successors(Some(6), |root| Some(root * 3))
        .take_while(|&root| root <= 10_000)
        .map(|root| (root, 3))
        .collect();
    assert_eq!(family, expected);
    println!(
        "roots=2..=10000_even tested_pairs={pairs} witnesses={family:?} elapsed_ms={}",
        start.elapsed().as_millis()
    );
}
