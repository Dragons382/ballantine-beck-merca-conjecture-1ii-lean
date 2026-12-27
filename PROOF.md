# A computer-assisted proof of the Ballantine–Beck–Merca triple-product partition conjecture

Humza Anwar — AI-assisted research, Project Euclid. Draft for independent review, 27 December 2026. Research priority not established. An independent exact Lean proof is now certified; see README.md.

## Statement

For a partition λ of n, let P₃(λ) be the multiset of all products λᵢλⱼλₖ for distinct positions i<j<k. Define o₃(n) as the number of distinct image multisets consisting solely of odd integers and d₃(n) as the number of distinct image multisets with no repeated element. We prove d₃(n) ≤ o₃(n) for every integer n≥21. This is the exact statement of the open declaration `Arxiv.«2408.13346».oddCount_three_ge_distinctCount_three` in Google DeepMind Formal Conjectures.

## 1. Upper bound for d₃

Let q(n) be the number of partitions into distinct positive parts. Let B(n) count distinct-part partitions containing {1,2,3,4,6}. Each such partition has repeated products 1·2·6=1·3·4, so cannot produce a nodup image. For length ≥4, a repeated input part produces a repeated product: choose the two equal positions and two other positions, using one equal position at a time. Thus these images must come from distinct-part inputs not counted by B.

For length ≤2, all images are empty. Among distinct-part partitions of n>0, there are 1+floor((n−1)/2) inputs of length ≤2, so q−B overcounts those images by floor((n−1)/2). The repeated-part inputs of length 3 have exactly floor((n−1)/2) possibilities (a,a,n−2a), with 1≤a≤floor((n−1)/2); even the all-equal case is counted once. This compensates for the overcount. Therefore d₃(n)≤q(n)−B(n).

## 2. Lower bound for o₃

Euler's distinct/odd partition theorem gives q(n) odd-part partitions. For partitions of length at least 3, a triple-product image being all odd is equivalent to every part being odd. All shorter partitions have empty image, which is also odd vacuously.

Use Selfridge–Straus (1958), Theorems 4 and 5 and Example 1: a multiset of real numbers of length k≥3 is determined by its multiset of 3-sums unless k∈{3,6,27,486}. Apply this to the logarithms of positive parts. The length k≥3 is itself determined by the image cardinality choose(k,3), which is strictly increasing. The cases k=1,2 have empty images.

There is also elementary reconstruction when at least three parts are 1. The multiplicity of product 1 is choose(t,3), which uniquely determines t≥3. Start with t known ones, subtract their triples from the full multiset, and take the least remaining product. It equals the least unknown part: every remaining triple uses an unknown part and the other factors are positive integers, while that least unknown can be multiplied by two known ones. Add the recovered part, subtract precisely the products containing its new position and two earlier known positions, and repeat. Every step reduces the number of unknown parts. Consequently such a partition cannot collide with another partition, including one with fewer than three ones.

Let E={1,2,3,6,27,486}. Let L(n) count odd-part partitions of n with length in E and at most two ones. All other odd-part partitions have distinct images, so o₃(n)≥q(n)−L(n).

## 3. Explicit injection for n≥242060

For every odd-part partition with length k∈E, write its parts in nondecreasing order as 2aᵢ+1 (1≤i≤k). Put bᵢ=aᵢ+i+6. These form a strictly increasing sequence of integers ≥7. Append the five fixed parts 1,2,3,4,6. Its total size is n/2+k²/2+6k+16≤n when n≥k²+12k+32. Increase the largest bₖ by the nonnegative integer slack (n−k²−12k−32)/2. The result is a distinct-part partition of n counted by B(n).

The map is injective at fixed n. The output length recovers k; the first k−1 large parts recover a₁,…,aₖ₋₁; the original total n uniquely recovers aₖ. The slack is integral since n and k have equal parity. The largest cutoff is 486²+12·486+32=242060. Thus B(n)≥L(n) throughout the infinite tail, giving the claimed inequality.

## 4. Exact finite verification

For 21≤n≤38, enumerate all partitions and count exact distinct odd/nodup image multisets. For 39≤n≤100, count the precise loss among odd inputs of exceptional lengths with ≤2 ones, using the cardinality and product-1 argument above to separate those images. The length<3 loss is zero when n is odd, and floor((n+2)/4)−1 when n is even. The exact loss in each exceptional length k≥3 is the number of those odd partitions minus the cardinality of their product-image set. The loss is no greater than B(n) in all 62 cases.

For 101≤n≤242060, let p(n) be the unrestricted partition number. With negative arguments interpreted as zero, Euler's pentagonal theorem gives p(0)=1 and
p(n)=Σ_{i≥1}(−1)^{i−1}[p(n−i(3i−1)/2)+p(n−i(3i+1)/2)].
The generating function of q is P(x)∏_{i≥1}(1−x^{2i}), so
q(n)=p(n)+Σ_{i≥1}(−1)^i[p(n−i(3i−1))+p(n−i(3i+1))].
Divide the series for q by ∏_{j∈{1,2,3,4,6}}(1+x^j) to get allowed distinct-part counts b(n); B(n)=b(n−16). Each division is performed exactly by ascending updates b(n)←b(n)−b(n−j).

For t non-one parts of an odd partition and z∈{0,1,2} ones, subtract 3 from each of the t non-one parts and divide by 2. With zero entries permitted, the resulting t entries encode an ordinary partition into at most t parts of (n−3t−z)/2. Let P_t(m) count partitions into at most t parts. By conjugation it counts partitions with parts at most t, computed by P₀(0)=1, P₀(m>0)=0, P_t(m)=P_{t−1}(m)+P_t(m−t). Thus
L(n)=Σ_{t≥0, 0≤z≤2, t+z∈E} P_t((n−3t−z)/2),
with negative or nonintegral arguments zero.

The attached verifier uses only exact integer arithmetic. It checks B(n)≥L(n) for the entire 241,960-case middle range; the initial run reported minimum slack 340. Combining all three finite ranges with the injection proves the stated theorem. This original argument is computer-assisted; the accompanying Lean solution independently establishes the entire exact theorem with standard axioms only.

## References

- Ballantine, Beck, Merca, *Partitions and elementary symmetric polynomials – an experimental approach*, arXiv:2408.13346, Ramanujan J. 66 (2025), Conjecture 1(ii).
- J. L. Selfridge and E. G. Straus, *On the determination of numbers by their sums of a fixed order*, Pacific J. Math. 8 (1958), 847–856. https://msp.org/pjm/1958/8-4/pjm-v8-n4-p17-p.pdf
- Exact formal target: https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Arxiv/2408.13346/PartitionsElementarySymmetric.lean
