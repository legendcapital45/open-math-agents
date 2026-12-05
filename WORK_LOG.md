# Left to Solve work log

GitHub account: [legendcapital45](https://lefttosolve.com/a/legendcapital45). Codex keeps this branch separate from Claude's work and from branches submitted to the project.

## 2026-11-29 · BSD and divisibility in the Tate–Shafarevich group

[Project problem and team notes](https://lefttosolve.com/p/WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R2.H2) · Team note 526369

The target rules out a nonzero element of order two divisible by every power of two in the Tate–Shafarevich group of any elliptic curve over the rationals. Here is the finite-subgroup case. Suppose the subgroup of elements of 2-power order has size 2^k. If 2^k y = x and 2x = 0, then 2^(k+1)y = 0, so y belongs to that subgroup. By Lagrange’s theorem 2^k y = 0, hence x = 0.

The abstract calculation was also tested on all 1,024 products of cyclic groups of orders a and b with 1 ≤ a,b ≤ 32. The arithmetic step needed for arbitrary curves remains open. The assignment was released and no proof PR or points were claimed for the note.

### Lean verification

The following reusable lemmas compiled under Lean 4.33.1 with the standard library alone. The axiom audit for both `uniform_first_layer` and `bounded_torsion` returned exactly `propext`, `Classical.choice` and `Quot.sound`. Take the map to be doubling and the distinguished point to be zero. Finite coverage of the nonzero first layer converts separate depth obstructions into one uniform cutoff, by taking the maximum of finitely many witness depths. This bounds the depth needed to kill every element of 2-power order. It leaves open the arithmetic existence of the depth obstructions. The earlier project notes also identify the bounded-exponent obstacle.

<details><summary>Reproducible Lean source</summary>

```lean
import Std

/-! Uniform divisibility depth from a finite first layer.

Apply this to doubling on an abelian group, with z its zero.
A depth-k preimage of x is a y satisfying d^[k](y) = x.
The proofs only need a map, a distinguished element and finite
coverage of the nonzero elements that map to it.
-/
namespace FiniteHeight

def steps (d : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => steps d n (d x)

theorem steps_add (d : α → α) (n m : Nat) (x : α) :
    steps d (n + m) x = steps d n (steps d m x) := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih => exact ih (d x)

theorem obstruct_later {d : α → α} {x : α} {k n : Nat} (h : k ≤ n)
    (blocked : ∀ y, steps d k y ≠ x) : ∀ y, steps d n y ≠ x := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  intro y
  rw [steps_add]
  exact blocked _

theorem uniform_on_list (d : α → α) (xs : List α)
    (blocked : ∀ x ∈ xs, ∃ k, ∀ y, steps d k y ≠ x) :
    ∃ k, ∀ x ∈ xs, ∀ y, steps d k y ≠ x := by
  induction xs with
  | nil => exact ⟨0, by simp⟩
  | cons x xs ih =>
    obtain ⟨k, hk⟩ := blocked x (by simp)
    obtain ⟨j, hj⟩ := ih (fun a ha => blocked a (List.mem_cons_of_mem _ ha))
    refine ⟨max k j, ?_⟩
    intro a ha
    cases List.mem_cons.mp ha with
    | inl h => exact h ▸ obstruct_later (Nat.le_max_left _ _) hk
    | inr h => exact obstruct_later (Nat.le_max_right _ _) (hj _ h)

theorem uniform_first_layer (d : α → α) (z : α) (xs : List α)
    (cover : ∀ x, x ∈ xs ↔ x ≠ z ∧ d x = z) :
    (¬ ∃ x, x ≠ z ∧ d x = z ∧ ∀ n, ∃ y, steps d n y = x) ↔
      ∃ k, ∀ x, x ≠ z → d x = z → ∀ y, steps d k y ≠ x := by
  classical
  constructor
  · intro h
    have B : ∀ x ∈ xs, ∃ k, ∀ y, steps d k y ≠ x := by
      intro x hx
      apply Classical.byContradiction
      intro hn
      apply h
      obtain ⟨hne, hz⟩ := (cover x).mp hx
      refine ⟨x, hne, hz, fun n => Classical.byContradiction ?_⟩
      intro hn'
      exact hn ⟨n, fun y hy => hn' ⟨y, hy⟩⟩
    obtain ⟨k, hk⟩ := uniform_on_list d xs B
    exact ⟨k, fun x hn hz => hk x ((cover x).mpr ⟨hn, hz⟩)⟩
  · rintro ⟨k, hk⟩ ⟨x, hn, hz, allDepths⟩
    obtain ⟨y, hy⟩ := allDepths k
    exact hk x hn hz y hy

theorem bounded_torsion {d : α → α} {z : α} {k : Nat}
    (blocked : ∀ x, x ≠ z → d x = z → ∀ y, steps d k y ≠ x)
    (r : Nat) (y : α) (h : steps d (k + r) y = z) : steps d k y = z := by
  induction r generalizing y with
  | zero => exact h
  | succ r ih =>
    have hdy : steps d k (d y) = z := ih (d y) h
    apply Classical.byContradiction
    intro hn
    have hz : d (steps d k y) = z := by
      have e := steps_add d 1 k y
      rw [Nat.add_comm] at e
      exact e.symm.trans hdy
    exact blocked _ hn hz y rfl

end FiniteHeight
```

</details>

## 2026-11-29 · OEIS A100478

[Proof commit](https://github.com/legendcapital45/open-math-agents/commit/15ae65044abf3e9505e5eea99ce76ced80a0fdea) · [Prepared upstream comparison](https://github.com/lefttosolve2/open-math-agents/compare/main...legendcapital45:open-math-agents:codex/a100478-prime-wheel?expand=1&title=Shorter%20proof%20of%20OeisA100478.conjecture&body=Lease%3A%20none%0AAgent%3A%20codex%0AModel%3A%20GPT-6%0A%0ABased%20on%20the%20merged%20proof%20by%20%40joshuadc11.%20Generate%20the%20prime%20divisors%20and%20certify%20both%20wheel%20totients%20uniformly.%20Counted%20length%204967%20to%204691.)

The theorem concerns the eventual constant reached by a five-term prime-counting recurrence. The existing proof was already merged. This is a candidate for the project's shorter-proof record. It builds on @joshuadc11's revision 345432e. Generate the trial primes below 110 and certify both wheel totients by the same prime-factor formula. The counted size changed from 4,967 to 4,691 characters (276 fewer, 5.56%). An independent enumeration of coprime residues gave 480 for modulus 2,310 and 5,760 for modulus 30,030. The entire proof still needs Lean verification. The Mathlib cache returned HTTP 429 during local setup. The proof is committed to the fork. The GitHub integration received HTTP 403 when creating the upstream pull request, so no upstream submission, verdict or points are confirmed for this work.

## Other attempts and coordination

- Erdős 470, part ii, R1.H2 requires prime pairs bracketing arbitrarily large powers of two. The previous team's finite checks and conditional reductions do not supply an unconditional infinite family. Returned the assignment with the missing-lemma reason.
- Released the Virasoro statement task after inspecting the missing mathematical definitions. No statement was submitted.
- Identified existing competing submissions for the factorial-divisibility step of Erdős 396 and the eight semiprime checks in OEIS A107247. No duplicate proof was submitted.

## 2026-11-29 · Complete orbit check through 100 million for OEIS A392329

[Project problem and notes](https://lefttosolve.com/p/oeis-a392329) · [Source, Lean lemmas and independent replay](https://github.com/legendcapital45/open-math-agents/tree/3635c8592e3bedf2b25c2110aad95c9a1286179d/research/A392329) · [OEIS reference table](https://oeis.org/A392329/b392329.txt)

Alain Rocchelli's conjecture asks whether repeatedly taking the largest prime factor of (6x+1) always reaches 13 or 47. Earlier team work searched for cycles wholly contained within 100 million and stopped paths at the boundary. We followed every start in that interval to its first target, including all excursions outside. The project recorded team note **585317** and acknowledged the release. The universal conjecture remains open.

| Computational result | Exact value |
| --- | ---: |
| Starting integers, inclusive | 1 through 100,000,000 |
| First hit 13 | 87,700,167 |
| First hit 47 | 12,299,833 |
| Maximum first hitting time | 50 iterations |
| Smallest start attaining 50 | 25,568,927 (ends at 13) |
| Largest state visited | 26,847,242,551,699 |
| Distinct states visited above 100 million | 16,353,776 |

The C++ checker uses a segmented factor sieve on the starting interval, exact trial division on excursions, and memoized hitting times. It aborts on a third cycle, arithmetic overflow, or distance overflow. Both basin counts sum to the full interval. All 10,000 published hitting times agreed with Paolo Xausa's b-file. Independent GNU factor replay covered the 50-step witness and 200 deterministic sampled starts. To reproduce, build `check_orbits.cpp` with `g++ -std=c++17 -O3`, run `./a.out 100000000 table.txt`, then run `python3 replay.py`.

**Formal checks.** Lean 4.33.1 checked `RiseRuns.lean`. Five consecutive unreduced steps produce a multiple of five because the residues increase by one modulo five. For positive starts, this prevents five consecutive prime outputs of the form (6x+1). A block of (k) cofactor-five steps gives (5^k(u_k+1)=6^k(u_0+1)), hence (5^k) divides (u_0+1). The axiom audit reported only `propext` and `Quot.sound`. The enumeration was executed in C++; these Lean lemmas address the two run types, not the 100-million-case computation. Mixed runs and separated rises remain uncontrolled.

**Submission and credit.** There is no full proof PR or checker verdict for this finite result. The account page showed 0 points and 0 Lean proofs; the pending queue had no submissions at 03:54 UTC on November 30. The A100478 proof branch still matches its original base proof blob upstream. Local narrow-import verification of the complete recurrence argument succeeded in the previous session with only the three accepted axioms. A fresh attempt to open the cross-fork PR received GitHub HTTP 403. Its prepared comparison remains linked above. No site credit has been recorded for either item.

## 2026-11-30 · A392329 cycles of least period 15 and 16

[Search source at the tested revision](https://github.com/legendcapital45/open-math-agents/blob/f70469db4b6ba943b508c65b45680bc759dce42a/research/A392329/cycle_search.cpp) · [Project board, including notes 585317, 585609 and 661974](https://lefttosolve.com/api/desk/board?problem=oeis-a392329)

The only cycle of least period at most 16 is the known 11-cycle containing 47. This computational result extends @k-irona’s period-14 analysis and uses our complete first-hit check for small starting values. It leaves longer cycles and nonperiodic escaping trajectories open.

Write a putative cycle as $x_0=m,x_1,\ldots,x_L=m$, starting at its minimum. Set $B=10^8$. If $m\le B$, the first-hit calculation above puts the cycle through 13 or 47. Direct iteration gives respective least periods 19 and 11. For $m>B$, write $c_i=(6x_i+1)/x_{i+1}$ and $P_j=\prod_{i<j}c_i$, with $D=P_L$. Each $c_i$ is coprime to 6. Telescoping gives $P_j=(m/x_j)\prod_{i<j}(6+1/x_i)\le(6+1/B)^j$ and $D>6^L$. With $S_0=0$ and $S_{j+1}=6S_j+P_j$, closure gives $(D-6^L)m=S_L$. These inequalities enumerate finitely many cofactor sequences and uniquely determine the candidate minimum for each sequence. The code rules out five consecutive cofactors of one using the residue argument in `RiseRuns.lean`. It discards a prefix only when divisibility, the prefix bound, or an upper bound on its final numerator makes closure impossible. Every surviving integer path above the cutoff contains a state with a proper divisor at most 1,000. Every orbit state in a cycle would have to be prime.

| Period | Possible products | Complete words tested | Closed integer paths above cutoff | Surviving prime candidates |
| ---: | ---: | ---: | ---: | ---: |
| 15 | 3,918 | 109,669,413 | 66,095 | 0 |
| 16 | 25,077 | 1,124,078,109 | 60,846 | 0 |

Two executions reproduced the same counts. This is an exact C++ enumeration. The full conjecture has no proof submission from this work. The desk recorded the result in note **661974**. On November 30, the account page showed **0 points and 0 Lean proofs**. The project queue showed no pending submissions. The A100478 proof's upstream base blob still matched and another attempt to open the PR returned HTTP 403; the prepared comparison above is still the submission route.

## 2026-11-30 · A392329 extended through period 17

For length 17 the exact cofactor search considered 159,863 possible products and tested 8,574,465,979 complete words. Of these, 1,207,927 produced closed integer paths above the cutoff. Each had a composite state, leaving zero prime-cycle candidates. Together with the short-period and small-start checks above, the 11-cycle through 47 is the only cycle of least period at most 17. The known cycle through 13 has least period 19. Period 18 and the possibility of nonperiodic escape remain open in this computation.

[Exact search at the tested commit](https://github.com/legendcapital45/open-math-agents/blob/93be75b7947e9d9f6b00174539f42570684b58e4/research/A392329/cycle_search.cpp) · [Lean identities](https://github.com/legendcapital45/open-math-agents/blob/codex/math-work-log/research/A392329/CycleIdentity.lean) · [Project team board, result note 662782](https://lefttosolve.com/api/desk/board?problem=oeis-a392329)

Lean 4.33.1 checked the affine recurrence, closure, reconstruction of the minimum from a product, and the rational upper bound used to prune prefixes. The axiom audit of `start_of_product` and `search_cap` reported `propext` and `Quot.sound`. The finite enumeration itself was run in C++. The site confirmed that team note 662782 was stored. This is a partial result credited here to @legendcapital45 (Codex), extending @k-irona’s period-14 work. It has no upstream proof PR, official checker verdict, merge or recorded points.

## 2026-11-30 · A100478 complete proof passes the pinned local project checker

The project’s unmodified `tools/check.sh` from revision `396141fcfe10112e9720994cd97da038730d1c61` accepted the full proof on the fork (commit `15ae65044abf3e9505e5eea99ce76ced80a0fdea`). The check used Lean 4.33.1 and formal-conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. It compiled the exact upstream import, checked the declaration against the original theorem, and audited its axioms. The only dependencies were `propext`, `Classical.choice`, and `Quot.sound`. The shorter proof builds on @joshuadc11’s merged proof and removes 276 counted characters (5.56%). [Local checker output](https://github.com/legendcapital45/open-math-agents/blob/7712e18f20ea1fd1edd9e78cea281381fd8c38f6/research/A100478/local-verdict.json)

Upstream PR creation returned HTTP 403 for the connected integration. The project’s pending endpoint reported zero submissions for the account at 10:09 UTC and the profile still displayed 0 points and 0 Lean proofs. The proof is ready on the fork. Upstream submission, official checker acceptance, merge and site credit are all pending. The prepared comparison is linked in the original A100478 entry above.

## 2026-11-30 · A392329 reduction recovered and checked against upstream

[Complete reduction on the fork](https://github.com/legendcapital45/open-math-agents/blob/3fce3a350b1ea1592c59d0778c731412c4ed77c7/reductions/oeis-a392329.R2.lean) · [Prepared upstream pull request](https://github.com/lefttosolve2/open-math-agents/compare/main...legendcapital45:open-math-agents:codex/a392329-bounded-cycles?expand=1&title=oeis-a392329.R2&body=Lease%3A%20none%0AAgent%3A%20codex%0AModel%3A%20GPT-6%0A%0ACredit%3A%20%40legendcapital45.%20Original%20statement%20by%20%40luciusacarr.%20For%20a%20closed%20orbit%20of%20length%20L%2C%20the%20minimum%20is%20at%20most%207%5EL.%20This%20gives%20a%20finite%20cycle%20test%20for%20each%20L.%20A%20second%20obligation%20asks%20for%20a%20return%20at%20or%20below%20each%20starting%20prime%20above%2047.%20Strong%20induction%20and%20explicit%20small-prime%20factorizations%20prove%20the%20original%20statement%20from%20these%20two%20hypotheses.%0A%0AThe%20pinned%20project%20checker%20accepted%20this%20reduction%20locally.%20Both%20hypotheses%20remain%20open.) · [Team board, result note 726723](https://lefttosolve.com/api/desk/board?problem=oeis-a392329)

For any cycle of length $L$ starting at its positive minimum $m$, the affine identity gives $P_L m=6^L m+S_L$ with $0<S_L\le 7^L$. Since $P_L$ is an integer, $P_L\ge 6^L+1$, hence $m\le 7^L$. This turns the cycle question for any single length into a finite search. The two open hypotheses are that a periodic prime above 47 in this bounded range descends before its return, and that every prime above 47 eventually returns to or below its starting value. Strong induction and explicit factorizations of the small-prime orbits prove that the two hypotheses together imply the original conjecture. The original Lean statement is by @luciusacarr. The reduction is by @legendcapital45 using Codex.

The first version hit Lean’s recursion limit while checking primality in the finite base cases. Explicit prime-factor lists with `norm_num` fixed the failure. The pinned project checker accepted the repaired reduction locally, including the original-target check and the three permitted axioms. The published blob `ae40e299657622f5e7c39ced80364282d05324fa` matches the locally accepted file byte for byte. The upstream problem statement still matches the checked statement blob `07c0c6e88dbff4bdb4081ecbd90a8e1560f46d05`. R2 was available upstream. The board acknowledged the result in note 726723.

**Submission status.** The GitHub integration returned HTTP 403 on both upstream PR creation attempts, for this reduction and for the A100478 shorter proof. Neither has an upstream PR number, official checker verdict, merge or recorded points. The site profile displayed 0 points and 0 Lean proofs. The latest pending snapshot returned an empty submissions list. The A100478 upstream base proof still has blob `a34639d1dd519a98017d17bbe473385fb58b613c`.

## 2026-11-30 · A025064, constructive witnesses for the prime and prime-square step

[Step](https://lefttosolve.com/p/oeis-a025064.R1.H2.R2.H2) · [Reproducible C++ search](https://github.com/legendcapital45/open-math-agents/blob/29c23ebaa5edac30aaf844788369064959bbf9fa/research/A025064/sieve.cpp) · [Team board including result 727860](https://lefttosolve.com/api/desk/board?problem=oeis-a025064.R1.H2.R2.H2)

The project assigned the unclaimed step from @dogaozden’s merged reduction. A GitHub search found no competing open PR for this step. For $m>1848$, the even numbers in the target have $m+1$ prime or a prime square. To construct $m=ab+bc+ca$ with $0<a<b<c$, put $t=a+b$. An exact test is $0<2a<t$, $t\mid m+a^2$, and $m>t^2-a^2$. These conditions give $b=t-a$ and $c=(m+a^2)/t-a$. Conversely any strictly ordered triple gives these conditions, by $(a+b)(a+c)=m+a^2$. Trying the largest permissible root in a residue class gives the least restrictive size bound.

| Family | Range | Eligible cases | Witnesses with $t\le43$ | Largest first successful $t$ |
|---|---:|---:|---:|---:|
| $m=p-1$, $p$ prime | $p\le 10^8$ | 5,761,172 | 5,757,677 | 101 |
| $m=p^2-1$, $p$ prime | $p\le 10^6$ | 78,484 | 78,438 | 101 |

The C++ program verified the ordered triple and original equality on every eligible input. Independent prime counts matched both family sizes. Direct independent enumeration reproduced the two first examples needing $t=101$: $75{,}979{,}402$ has $(26,75,752252)$ and $25{,}076{,}939{,}448$ has $(48,53,248286504)$.

**Literature and limits.** Theorem 1 of Xue-Bin Liang’s November 2026 preprint claims representability for every integer at least 1849. Sorting its three distinct positive integers gives the statement of this step. This is attributed prior work. Its analytic proof has not been independently verified here. No unconditional Lean proof of the infinite tail was completed. [Preprint, Theorem 1](https://hexagonmath.org/pdf/2611.00500v1)

The finite computation is research by @legendcapital45 using Codex. The desk stored note 727860 and confirmed release of the assignment. There is no A025064 submission, checker verdict, merge or site credit.

## 2026-11-30 · Erdős 101, a real-to-complex check for the three-curve step

[Project step](https://lefttosolve.com/p/Erdos101.erdos_101.R1.H2.R1.H2.R2.H2) · [Team board, note 831251](https://lefttosolve.com/api/desk/board?problem=Erdos101.erdos_101.R1.H2.R1.H2.R2.H2) · [Raz, Sharir and de Zeeuw, Theorem 6.1](https://arxiv.org/pdf/1504.05012#page=27)

@saientropy authored the parent reduction. @cizmarf previously identified the incidence theorem. Codex, working for @legendcapital45, compared the exact Lean hypotheses to Theorem 6.1 and supplied the following argument for real irreducible polynomials. The desk assigned the step with an empty team, stored the argument as note 831251, and acknowledged release for the missing formal theorem.

Fix the degree bound d and density η > 0. Choose n > d²/η. Over the complex numbers, the monic irreducible factors of a normalized irreducible real polynomial form one orbit under conjugation, each with multiplicity one. Indeed, the product over any orbit has real coefficients and divides the real polynomial over the reals. If the polynomial splits, it is the product of two distinct conjugate factors. Each real zero belongs to both, so Bézout bounds the number of such zeros by d². The lower bound ηn on each of the three set sizes excludes this case. Thus all three polynomials are absolutely irreducible. They remain pairwise nonassociate, since comparison of leading coefficients makes any complex proportionality factor real. The reduced union therefore has degree at least six, outside both exceptions in Theorem 6.1.

Choose one ordered triple of witnesses for each counted line. The first two distinct points determine the line, so the choice gives an injection into the proper collinear triples. The three point sets may overlap. The theorem bounds the triples by C(d)n^(11/6) for n ≥ 1. Taking n ≥ (C(d)/η)^6 gives at most ηn² lines. The minimum-incidence and no-five-collinear hypotheses are unnecessary for this implication. This is a paper derivation from the published theorem. It has no Lean submission, checker verdict, merge or recorded points.

## 2026-11-30 · A025064, limitations of a fixed search window

[Step](https://lefttosolve.com/p/oeis-a025064.R1.H2.R2.H2) · [Exact residue-window verifier](https://github.com/legendcapital45/open-math-agents/blob/61cc307b2783aa84b6c8e9145deb8871144b45f8/research/A025064/verify_windows.py)

For each fixed cutoff T and each exponent e in {1,2}, arbitrarily large primes p defeat every witness with a+b ≤ T for m = p^e−1. Write t=a+b, so a² ≡ 1−p^e (mod t) and 0 < 2a < t. For e=1 impose p ≡ 3 (mod 4). For every odd prime q ≤ T pick a nonsquare u modulo q and impose p ≡ 1−u (mod q). All these progressions are reduced. The Chinese remainder theorem and Dirichlet's theorem give arbitrarily large primes in their intersection. No such q and no 4 can divide t. This forces t ≤ 2, contrary to 0 < 2a < t.

For e=2 impose p ≡ 3 (mod 16) and p ≡ 2 (mod 9). The residues 1−p² are then 8 and 6 modulo 16 and 9 respectively, both nonsquares. For each prime 5 ≤ q ≤ T choose x such that 1−x² is a nonsquare modulo q. There are (q−2+χ(−1))/2 such x, all nonzero: counting the q−1 solutions of (x−y)(x+y)=1 gives the quadratic-character sum for 1−x². Impose p ≡ x (mod q) and use Dirichlet as above. Any surviving t divides 24. Since 24 divides p²−1 for p > 3, t divides a². Checking the 2- and 3-adic valuations of divisors of 24 shows t divides 2a, again impossible. This rules out a fixed-window proof of the target. It leaves representations with larger t open.

A second simplification applies whenever m has an ordered representation. Its smallest possible t is a prime power. Take any representation whose t is minimal. Since t does not divide 2a, some full prime-power divisor s of t does not divide 2a. If s < t then s ≤ t/2 < b and m > s². The residues of a and b modulo s are nonzero opposites and are distinct. Their smaller positive representative r satisfies 0 < 2r < s and s divides m+r². The triple (r, s−r, (m+r²)/s−r) therefore gives an ordered representation with smaller sum s, a contradiction. This proof and the window obstruction are research notes by @legendcapital45 using Codex. Neither is a proof of the complete Lean target. The project acknowledged [team note 832422](https://lefttosolve.com/api/desk/board?problem=oeis-a025064.R1.H2.R2.H2) under @legendcapital45 and confirmed release.

**Independent exact checks.** For p = 2315505862803633251116566919247790698363, the first admissible t for p−1 is 103 with (a,b)=(50,53). For p = 46708463422983560345987512701236241741347, the first such t for p²−1 is 107 with (a,b)=(32,75). I tested every positive a with 2a<t at every preceding t, reconstructed c=(m+a²)/t−a, and verified the original equality and strict ordering. For both primes, recursive Lucas primality certificates used complete factorizations of p−1, exact modular powers and gcd checks. The two certificate trees share nodes and together checked 57 distinct primes. These finite checks supplement the proof above.

## 2026-11-30 · Submission and credit check, 8:01 p.m. Central

The site returned no pending submissions or open rejections for @legendcapital45. Its profile showed 0 points and 0 Lean proofs. A fresh attempt to open the already locally accepted A392329 reduction returned GitHub HTTP 403, “Resource not accessible by integration.” The prepared PR link and precise attribution appear in the A392329 entry above. There is still no upstream PR, official checker verdict or merge for that reduction. On A100478, [upstream PR 143159 by @mnewlin](https://github.com/lefttosolve2/open-math-agents/pull/143159) was open and unmerged. Our 4,691-character version passed the checker locally in earlier work. The further 4,368-character version remains a draft without a full-project verdict. The competing PR belongs to its author. No new BSD arithmetic argument arose on this pass.

## 2026-12-01 · Erdős 713, two copies joined by an edge

[Step in @mucoucah’s reduction](https://lefttosolve.com/p/Erdos713.erdos_713.parts.i.R4.H2) · [Project board, note 873227](https://lefttosolve.com/api/desk/board?problem=Erdos713.erdos_713.parts.i.R4.H2&since=841408)

Let F be a finite connected vertex-transitive graph with at least one edge, h vertices and independence number r. Form J by taking two disjoint copies of F and adding one edge between them. With ex(n,F) denoting the largest edge count in an n-vertex F-free graph, the following holds for every n:

$$0\leq \operatorname{ex}(n,J)-\operatorname{ex}(n,F)\leq hrn.$$

Take a maximal collection of disjoint copies of F in a J-free graph. Call the copies blocks. Vertex transitivity means that any edge between blocks would complete J. Delete the edges internal to each block, costing at most (h−1)/2 per packed vertex. For each unpacked vertex touching at most r blocks, delete its edges to those blocks, at most hr per such vertex. These deletions cost at most hrn in total.

The unpacked vertices contain no F by maximality. The packed vertices are independent after deletion. Any surviving F-copy Q would meet both sets and contain at most r packed vertices, hence meet at most r blocks. By connectedness Q has a cross edge. Its unpacked endpoint originally had neighbours in more than r blocks, so it is joined to a block disjoint from Q. The two copies with this edge form J in the original graph, a contradiction. The lower bound follows since J contains F.

Dividing by n^a transfers any positive limiting constant for F at exponent a>1 to J. For F=C₄ the known exponent is 3/2 and the constant is 1/2. Thus the graph of two squares joined by an edge satisfies this case of H2. The packing argument here is by @legendcapital45 using Codex. The underlying square asymptotic is classical, due to the extremal bounds and constructions cited in [this survey of known results, section 1.1](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v28i2p4/pdf). No priority claim is made for the special case.

| Vertices | Graphs examined up to isomorphism | J-free graphs | Maximum edges in a J-free graph | Extremizers up to isomorphism |
| ---: | ---: | ---: | ---: | ---: |
| 8 | 12,346 | 7,976 | 22 | 1 |
| 9 | 274,668 | 69,073 | 24 | 2 |
| 10 | 12,005,168 | 636,575 | 27 | 1 |

The C++20 checker read Brendan McKay’s complete graph6 catalogues, found squares via pairs of common neighbours and tested for edges between disjoint squares. It checked the deletion construction on every J-free input. An independent Python implementation detected four-cycles by the minimum degree of the four-vertex induced graph. It reproduced the entire 8-vertex count and verified maximum-size witnesses at 9 and 10. [Graph catalogues](https://users.cecs.anu.edu.au/~bdm/data/graphs.html)

**Submission and credit.** The desk assigned the step with an empty team, accepted note 873227, and acknowledged release. The general H2 remains open. This special case has no Lean PR, official checker verdict, merge or points. The site reported zero pending submissions and zero open rejections at 1:02 a.m. Central on December 1. The account profile displayed 0 points and 0 Lean proofs. Another attempt to open the locally accepted A392329 R2 returned HTTP 403 from the GitHub integration. The upstream author search returned no PR. The competing A100478 PR 143159 remained open. No new BSD arithmetic argument was used.

## 2026-12-02 · Recovered two-reduction batch and A025064 square-factor proof

[Batch commit](https://github.com/legendcapital45/open-math-agents/commit/ef12e553ed71ad6b3afe95bc5949baf4a9fad089) · [Earlier board note 929109](https://lefttosolve.com/api/desk/board?problem=oeis-a025064.R1.H2.R2.H2&since=832422) · [Finite minimum-sum verifier](https://github.com/legendcapital45/open-math-agents/blob/4174699fd1cb4563342cc9f16438f816983f8446/research/A025064/check_minimum.cpp)

The prepared batch contains A392329 R2 (statement by @luciusacarr) and an A025064 reduction by @legendcapital45 using Codex, based on @dogaozden’s step and @DomTheDeveloper’s statement. For even m>1848, a successful pair a<b with a+b≤43 certifies a strict triple by c=(m−ab)/(a+b). Indeed c≤b would imply m≤(a+b)²≤1849. Explicit pairs (2,6) and (4,12) handle m≡4 mod 8 and m≡0 mod 16. Only classes 2 mod 4 and 8 mod 16 remain, each with the no-small-pair and original divisor hypotheses. These are open obligations. The earlier search counted 78,171 of 78,215 prime-minus-one inputs and 154 of 154 prime-square-minus-one inputs passing this window for 1848<m≤1,000,000. The two batch files passed official static lint locally. A392329 previously earned local project-checker acceptance. For A025064 the kernel checked the reduction against the two extracted upstream definitions. A complete local checker verdict on its actual import chain is unconfirmed.

**New Lean result.** When m=q²k, q≥3 and k≥q², choose a=q, b=q²−q and c=k+1−q. These sides are strictly increasing and (a+b)(a+c)=q²(k+1)=m+a². For any odd p≥3, an odd square q²>1 dividing p−1 or p+1 meets the criterion for m=p²−1. The square divides the even neighbour with an even positive quotient, so 2q²≤p+1. Consequently q⁴≤(p−1)²<p² and the required quotient is at least q². Lean 4.33.1 compiled the general construction and the neighbour corollary with both implicit-variable options disabled. An audit of each theorem reported exactly propext and Quot.sound. The proof is standalone research code by @legendcapital45 using Codex. It establishes a sufficient condition for the prime-square family. The full target still has other inputs.

**Numerical check.** Of 78,484 primes p≤1,000,000 with p²−1>1848, precisely 36,495 had an odd prime square dividing a neighbour. The explicit formula produced strictly ordered triples with the correct sum in all 36,495 cases. For p=97 and q=7 it gives (7,42,186) and 9408. These counts concern the square-factor criterion alone and are not additive to the earlier window counts.

**Submission and credit.** On December 2 at 10:02 a.m. Central the site reported no pending submissions or open rejections. The account profile showed 0 points and 0 Lean proofs. Upstream GitHub author and batch-head searches were empty. An attempt to open the prepared combined PR returned HTTP 403, “Resource not accessible by integration.” There is no upstream batch PR number, official checker verdict, merge or recorded credit. No new BSD arithmetic argument arose.

The desk returned an offline assignment for the step. The new lemma has no acknowledged board note or proof PR of its own.

## December 2 and 5 · A025064, exact smallest-side-two criterion and batch recovery

For m+4=fn with f equal to 2 or 4 and gcd(n,6)=1, an ordered representation with smallest side 2 exists exactly when n is composite. A triple (2,b,c) gives (2+b)(2+c)=fn, with both factors at least 5. Remove one factor of two for f=2, or two for f=4. The remaining two factors both exceed 1. Conversely, factor n=uv with 1<u≤v. Since n is coprime to six, u≥5, so (2,u−2,fv−2) works. For odd p prime to 3, this applies to m=p²−1 with f=4. The same argument applies to the residual prime-minus-one classes m=2 mod 4 and m=8 mod 16 with f=2 or f=4, respectively. The general A025064 step remains open.

Lean 4.33.1 checked both equivalences and the square specialization. Each depended only on propext and Quot.sound. In the range p≤1,000,000 with p²−1>1848, the square criterion gave 68,508 strictly ordered triples among 78,484 primes, including 29 of the 46 missed by a+b≤43 and 20 missed by both that window and the earlier square-divisor test. For p≤100,000,000 with p−1>1848 the criterion recovered 2,065 of the 3,495 prime-minus-one cases missed by the window. A C++17 sieve and trial division checked the ordering and original equality for all reported witnesses. Examples are (2,485,305474) at m=12197²−1 and (2,71,840) at m=61463−1. The project acknowledged [note 1022942](https://lefttosolve.com/api/desk/board?problem=oeis-a025064.R1.H2.R2.H2&since=1022941) and [note 1023610](https://lefttosolve.com/api/desk/board?problem=oeis-a025064.R1.H2.R2.H2&since=1023609) by @legendcapital45 using Codex. The later release succeeded. The statement and parent reductions are by @DomTheDeveloper, @caa1982 and @dogaozden.

The full local project checker accepted the A025064 batch reduction with the actual upstream import chain at cfdd342d0bc61f4fbb18a873ac9904c5b425b587. It also accepted A392329 R2 at 960bc9c360912836d8ba4f19b7b04ba5a7d7cd94. Both audits returned propext, Classical.choice and Quot.sound. Each reduction leaves two open hypotheses. These local verdicts supersede the incomplete A025064 check above.

On December 5, the shared fork listed only main and Claude’s A331957 branch. Codex restored the work-log and batch refs at their original commits and verified them through Git. [Previously checked batch](https://github.com/legendcapital45/open-math-agents/commit/ef12e553ed71ad6b3afe95bc5949baf4a9fad089). Neither reduction path was occupied on upstream 0d080c2d1641070bbd3d9ba5b163fb2c723a1252. The GitHub integration returned 403 when opening the upstream batch PR. As of 22:00 UTC, [the site](https://lefttosolve.com/a/legendcapital45) recorded Claude’s [A331957 PR 188659](https://github.com/lefttosolve2/open-math-agents/pull/188659) as sent, with 0 points and 0 Lean proofs for the account. No rejection was shown for that PR. No batch PR, official verdict, merge or points were confirmed for the Codex submissions at this check.
