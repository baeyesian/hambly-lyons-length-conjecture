# The Hambly–Lyons Poisson averages recover the length of each shortest same-signature path

In §3 of *Uniqueness for the signature of a path of bounded variation and the reduced path group*
(Annals of Mathematics 171 (2010), 109–167,
[PDF](https://annals.math.princeton.edu/wp-content/uploads/annals-v171-n1-p02-p.pdf)), Ben Hambly
and Terry Lyons state Conjecture 3.14 (p. 143): the length of the tree-reduced path $\tilde\gamma$
can be recovered from the asymptotic behaviour of averages of $b_k = k!\,\|S_k(\gamma)\|_{\to A}$.
The $b_k$ are the factorially normalized norms of the signature, in the norm of their
Definition 3.12. They suggest that $\lim_{\alpha\to\infty}\bigl(1+\alpha^{-1}\log C_\alpha\bigr)$,
with the Poisson averages $C_\alpha = e^{-\alpha}\sum_k \alpha^k b_k/k!$, might give that length
directly. They prove this when $\gamma$ has a continuous unit-speed derivative (their Theorem 10).
This repository
proves the suggested identity for every continuous path $\gamma$ of bounded variation in
$\mathbb R^d$ and every shortest path $\eta$ with the same signature: the limit is the length of
$\eta$. That such an $\eta$ exists, and that it is the tree-reduced path, is Hambly–Lyons'
Corollary 1.6, which is not formalized here; the formalization checks that the hypothesis is
satisfiable by showing that a straight segment is its own shortest representative. The $k$-th-root
form of the length conjecture (WIAS 2026 Problem 8) is proved only conditionally: the limsup of
$b_k^{1/k}$ is the length unconditionally, and the limit is proved under the extra hypothesis that
the signature levels are eventually nonzero in the injective norm. When the length is 0 that
hypothesis fails and the limit is 0 instead; when the length is positive the hypothesis follows,
outside Lean, from Hambly–Lyons' Theorem 4 (the path is not tree-like) and the non-vanishing theorem
of Boedihardjo and Geng, neither of which is formalized here. The Lean 4 proof over Mathlib is
kernel-checked.

**Authorship.** The proof, its Lean formalization and the text of this repository were written by AI systems (Anthropic Claude and OpenAI GPT models) under the direction of the repository's author, who goes by Bayesian on Manifold Markets. No human has independently checked the mathematics; what the Lean kernel verifies is stated exactly in the Formalization section.

**Later work.** On 5 November 2026 Felix Medwed posted *Recovering the Length of a Path from its Signature* ([arXiv:2611.08030](https://arxiv.org/abs/2611.08030)), which proves the length conjecture of Chang, Lyons and Ni for bounded-variation paths in real Banach spaces and any reasonable tensor norms. That proof is independent of this repository and covers more ground. The proof here was first produced on 7 September 2026 and its Lean formalization was completed on 23 September 2026.

## The problem as posed

Hambly–Lyons, p. 143:

> CONJECTURE 3.14. The length of $\widetilde\gamma$ can be recovered from the asymptotic behaviour
> of averages of the $b_k$.
>
> It might be that $\lim_{\alpha\to\infty} 1 + \alpha^{-1}\log C_\alpha$ gives the length of
> $\widetilde\gamma$ directly, although the Poisson averages may have to be replaced in some way.

The notation, from pp. 140–143: let $\gamma:[0,1]\to\mathbb R^d$ be a continuous path of finite
length, and let $\tilde\gamma$ be the tree-reduced path, the unique shortest path with the same
signature as $\gamma$. Let $A=\operatorname{Hom}(\mathbb R^{d+1},\mathbb R^{d+1})$ with the operator
norm for the Euclidean norm, and for $x\in(\mathbb R^d)^{\otimes k}$ (Definition 3.12)
$$\|x\|_{\to A}=\sup_{\substack{F_i\in\operatorname{Hom}(\mathbb R^d,A)\\ \|F_i\|=1}}\bigl\|(F_1\otimes\cdots\otimes F_k)(x)\bigr\|_A,$$
where $F_1\otimes\cdots\otimes F_k$ is the linear map sending $v_1\otimes\cdots\otimes v_k$ to
$F_1(v_1)\cdots F_k(v_k)$. Then
$$b_k=k!\Bigl\|\int_{0<u_1<\cdots<u_k<1}d\gamma_{u_1}\otimes\cdots\otimes d\gamma_{u_k}\Bigr\|_{\to A},
\qquad C_\alpha=e^{-\alpha}\sum_{k=0}^\infty\frac{\alpha^k}{k!}b_k,$$
and the proposed identity is
$$\|\tilde\gamma\|_{1\text{-var}}=\lim_{\alpha\to\infty}\Bigl(1+\frac1\alpha\log C_\alpha\Bigr).$$

## Result

**Theorem.** Let $d\ge0$, let $\gamma:[0,1]\to\mathbb R^d$ be continuous and of bounded variation,
and let $\eta:[0,1]\to\mathbb R^d$ be continuous and of bounded variation, with the same signature as
$\gamma$ at every level, and with $\operatorname{length}(\eta)\le\operatorname{length}(\zeta)$ for
every continuous bounded-variation path $\zeta$ with the same signature as $\gamma$. Then, with
$b_k$ and $C_\alpha$ as above,
$$\lim_{\alpha\to+\infty}\Bigl(1+\frac{\log C_\alpha}{\alpha}\Bigr)=\operatorname{length}(\eta),$$
where length is the 1-variation for the Euclidean norm and $\alpha$ ranges over the reals.

**$k$-th-root form.** Under the same hypotheses, $\limsup_kb_k^{1/k}=\operatorname{length}(\eta)$.
If moreover $c_k=k!\,\|S_k(\gamma)\|_\varepsilon$ (injective norm) is positive for all large $k$,
then $c_k^{1/k}\to\operatorname{length}(\eta)$ and $b_k^{1/k}\to\operatorname{length}(\eta)$. These are
the theorems `HamblyLyons.limsup_root_length`, `HamblyLyons.root_length_injective` and
`HamblyLyons.root_length`; see *Consequence: the $k$-th-root form* for what the positivity
hypothesis requires.

## Scope

The theorem answers Conjecture 3.14 in the form the authors suggest, since it gives an explicit
formula for the reduced length in terms of averages of the $b_k$. It is the identity that
Hambly–Lyons propose after Conjecture 3.14, in their own norm and with their own Poisson averages.
It holds for every continuous bounded-variation path that has a shortest representative (item 1),
with no smoothness, planarity, angle or
nondegeneracy hypothesis. The points below say exactly how the formal statement relates to the
paper.

1. **The reduced path is characterized, not constructed.** The theorem is quantified over every
   $\eta$ of minimal length in the signature class of $\gamma$ (`IsReducedRepresentative γ η`).
   Below, such an $\eta$ is called a *shortest representative* of $\gamma$; the paper calls the
   unique one the reduced path. The formalization does not prove that a shortest representative
   exists, that it is unique (up to translation and reparametrization), or that it is the
   geometrically tree-reduced path. If $\gamma$ had no shortest representative, the statement would
   say nothing about $\gamma$. These facts are supplied by the paper. Corollary 1.6 (p. 115; proved
   on pp. 166–167) states that every bounded-variation path has a unique path of minimal length with
   the same signature, the reduced path. The paragraph before Conjecture 3.14 identifies it with
   $\tilde\gamma$. The identity is therefore proved for $\tilde\gamma$ given the paper's existence
   theorem, which is not formalized here. Uniqueness is not needed, since only the length of $\eta$
   enters the conclusion. The hypothesis is satisfiable: a straight segment $t\mapsto x+t\Delta$ is
   its own shortest representative, of length $|\Delta|$, because the level-one signature is the
   increment and so every path with the same signature has length at least $|\Delta|$
   (`HamblyLyons.segment_isReducedRepresentative`, `HamblyLyons.length_segment`,
   `HamblyLyons.norm_increment_le_length`). Finally, the shortest representative is compared only
   against continuous bounded-variation paths on $[0,1]$. Paths on other intervals are not in the
   Lean comparison class; that reparametrizing onto $[0,1]$ preserves signature and length is a
   standard fact not checked in Lean.
2. **Signature.** `signature γ k` is defined coordinatewise as the limit of ordered
   Riemann–Stieltjes sums over the uniform partitions of $[0,1]$, using only strictly increasing
   tuples of distinct cells. That these sums converge for every continuous bounded-variation path
   is itself a kernel-checked theorem (`Root_SignatureSumTendsto`), so the definition is a genuine
   limit and not a default value. The limit is the iterated Stieltjes integral
   $\int_{0<u_1<\cdots<u_k\le1}d\gamma^{w_1}_{u_1}\cdots d\gamma^{w_k}_{u_k}$ of the paper:
   `HamblyLyons.signature_eq_iterated_stieltjes` states that for any decomposition
   $d\gamma^c=\mu_c-\nu_c$ of the coordinate Stieltjes measures on $(0,1]$ into finite measures
   (one exists, `HamblyLyons.stieltjes_decomposition_exists`), each coordinate of `signature γ k`
   equals the product signed measure $\bigotimes_i(\mu_{w_i}-\nu_{w_i})$ of the ordered simplex,
   expanded multilinearly into products of finite measures.
3. **Norm.** `algebraTensorNorm` is exactly Definition 3.12 with $A=\operatorname{End}(\mathbb R^{d+1})$:
   Euclidean operator norms on both levels, the constraint $\|F_i\|=1$, the product in the order
   $F_1(v_1)\cdots F_k(v_k)$, applied to the full coordinate tensor. The main theorem is stated for
   the Definition 3.12 norm and the Poisson averages.

   The formal proof passes through the injective norm $\|\cdot\|_\varepsilon$ (covectors in the
   Euclidean dual unit ball). The kernel-checked lemma `Root_ScalarGrowth` states
   $\limsup_k\bigl(k!\,\|S_k(\gamma)\|_\varepsilon\bigr)^{1/k}=\operatorname{length}(\eta)$, and
   `Root_CLeB` gives $k!\|S_k\|_\varepsilon\le b_k$ by taking $F_i=\ell_i\cdot\mathrm{Id}$. The paper
   remarks (p. 140) that its lower bounds, stated in this norm, also hold in the projective norm, and
   that by its Theorem 8 they do not in general hold in the injective norm. This does not conflict
   with the route taken here. Theorem 8 is a constant-level statement: for a $C^3$ path of length
   $l$, $l^{-k}k!\,\|S_k\|$ in the Hilbert–Schmidt norm tends to a limit strictly below 1 unless the
   path is a segment. Only the exponential growth rate, the $k$-th root, is used here.

   The $k$-th-root form is stated in both norms: the limsup of
   $b_k^{1/k}$ unconditionally (`HamblyLyons.limsup_root_length`), and the limits of $c_k^{1/k}$ and
   $b_k^{1/k}$ under eventual positivity of $c_k$ (`HamblyLyons.root_length_injective`,
   `HamblyLyons.root_length`). Supermultiplicativity (`Root_CSupermultiplicative`) alone does not
   give the limit: $1,0,1,0,\dots$ is supermultiplicative and its roots alternate. The
   positivity hypothesis is not proved here; the section *Consequence: the $k$-th-root form*
   below states exactly what is proved, and *Unformalized remarks* says how the cited
   non-vanishing theorem of Boedihardjo–Geng 2019 bears on it.
4. **Degenerate dimension.** Lean's `sSup` of the empty set of reals is $0$. The supremum in
   Definition 3.12 is over an empty set only when $d=0$. There every path is constant, $b_k=0$ for
   $k\ge1$, $C_\alpha=e^{-\alpha}$, and both sides are $0$. For $d\ge1$ the set is nonempty and
   bounded above, so `sSup` is the true supremum. Similarly `tsum` and `Real.log` never reach their
   junk values: $0\le b_k\le\operatorname{length}(\gamma)^k$ makes the series summable, and
   $C_\alpha\ge e^{-\alpha}>0$ for $\alpha\ge0$, which is all the limit uses.
5. **Paths on $[0,1]$.** `BVPath` is a function $\mathbb R\to\mathbb R^d$ that is continuous and of
   bounded variation on $[0,1]$; it is constrained only on $[0,1]$, and neither the length nor the
   signature reads values outside it. Every continuous finite-length path on $[0,1]$ is such a
   function after any extension.
6. **Not covered.** Paths that are not continuous, paths of finite $p$-variation for $p>1$ (rough
   paths), other averaging schemes than the Poisson averages, rates of convergence, and any
   algorithm reconstructing $\tilde\gamma$ from its signature.
7. **Prior work.** Hambly–Lyons prove the following. For a $C^1$ path of length 1 parametrized by
   arc length, $\lim_kb_k^{1/k}=\lim_k\|k!\,X^k\|^{1/k}=1$ with the Hilbert–Schmidt norm on the
   tensor powers (Theorem 7, p. 137). For a path whose unit-speed derivative has modulus of
   continuity $o(\varepsilon^{3/4})$, $l^{-k}b_k\to1$ in the Definition 3.12 norm (Theorem 9,
   p. 142). And the Poisson identity proved here holds for paths whose unit-speed derivative is
   continuous (Theorem 10, p. 143, via display (3.11)).

   Chang, Lyons and Ni (C. R. Math. Acad. Sci. Paris 356 (2018),
   720–724) proved super-multiplicativity of the factorially normalized sequence,
   $(m+n)!\,\|S_{m+n}\|\ge m!\,\|S_m\|\;n!\,\|S_n\|$, under every reasonable tensor algebra norm
   (Theorem 1, p. 722; the class includes the projective and injective norms, and by their Lemma 1,
   p. 722, every such norm lies between those two), and deduced by Fekete's lemma that
   $\lim_n\|n!\,S_n\|^{1/n}$ exists for continuous tree-reduced paths of finite length (Theorem 3,
   p. 723). Their corrigendum (C. R. Math. Acad. Sci. Paris 356 (2018), no. 10, p. 987) states
   that their Corollary 1 is false, restricts the convergence statements to the indices $k$ with
   $S_k\ne0$, and notes that Boedihardjo and Geng proved the result that restores the unrestricted
   claim. Their Conjecture 1 (p. 724) reads: "Let $V$ be a Banach space, and $\gamma:J\to V$ be a
   path with finite length $L>0$. Then the signature of $\gamma$ satisfies that
   $\|n!S_n\|^{1/n}\to L$ as $n\to\infty$, under any reasonable tensor algebra norm." As printed it
   carries no tree-reduced hypothesis.

   Boedihardjo and Geng (C. R. Math. Acad. Sci. Paris 357
   (2019), no. 2, 120–129) proved that the signature of a continuous finite-length path has
   infinitely many zero levels only if the path is tree-like (Theorem 2, p. 121), and deduced that
   $\lim_n\|n!\,S_n\|^{1/n}=\sup_n\|n!\,S_n\|^{1/n}$ with no restriction on the indices, under any
   reasonable tensor algebra norm (Corollary 1, p. 121). Boedihardjo and Geng (Rev. Mat. Iberoam.
   39 (2023), 1973–2006, arXiv:2009.13082) proved the $k$-th-root formula, their (1.1),
   $\operatorname{Length}(\gamma)=\lim_n\|n!\,S_n\|^{1/n}$ in the projective norm, for planar paths
   under local bounds on the angle of $\gamma'$; they attribute the $C^1$ case to Hambly–Lyons and
   Lyons–Xu. Lyons and Xu (J. Funct. Anal. 272 (2017), 2933–2955) reconstruct piecewise linear
   paths from their signatures by hyperbolic development. Li and Gao (arXiv:2606.30055, June 2026)
   treat a different class, pure $m$-rough paths $\exp(tl)$ in reasonable tensor norms. For these
   they proved the exact limsup tail asymptotics
   $\limsup_n((n/m)!\,\|\pi_n(\exp l)\|_n)^{m/n}=\|l_m\|_m$, the local $m$-variation of the pure
   rough path.

   The open-problem list of the workshop "Algebraic and Geometric Aspects of Signatures and Rough
   Analysis" (WIAS Berlin, February 2026) records as Problem 8 (submitted by H. Boedihardjo) whether
   $\lim_n\|n!X^n_{0,1}\|^{1/n}=\|X\|_{1\text{-var}}$ for bounded-variation tree-reduced paths, with
   the norm unspecified. That is the $k$-th-root form, not the Poisson form proved here. The next
   section says what the formalization gives about it: the limsup form, and the limit only under
   an eventual-positivity hypothesis. Priority beyond these works is unverified.

## Consequence: the $k$-th-root form

Let $\eta$ be as in the theorem, $L=\operatorname{length}(\eta)$, and $c_k=k!\,\|S_k(\gamma)\|_\varepsilon$
in the injective norm ($c_0=1$). Kernel-checked:

- $\limsup_kc_k^{1/k}=L$ (`Root_ScalarGrowth`);
- $c_pc_q\le c_{p+q}$ for all $p,q$ (`Root_CSupermultiplicative`);
- $c_k\le b_k$ (`Root_CLeB`) and $b_k(\gamma)=b_k(\eta)\le L^k$ (`b_eq_of_sameSignature`,
  `Root_BLeLengthPow`);
- $\limsup_kb_k^{1/k}=L$ in the Definition 3.12 norm (`HamblyLyons.limsup_root_length`;
  Boedihardjo–Geng 2019 state the length conjecture in this limsup form, display (1.1), p. 121,
  there in the projective norm);
- if $c_k>0$ for all $k\ge k_0$, then $\lim_kc_k^{1/k}=L$ (`HamblyLyons.root_length_injective`) and
  $\lim_kb_k^{1/k}=L$ (`HamblyLyons.root_length`).
- if $L=0$, then $b_k^{1/k}\to0$ (`HamblyLyons.root_length_of_length_zero`).

The limit of $c_k^{1/k}$ is proved directly from supermultiplicativity and the limsup identity
(`proof.md`, Section 10). Take $n\ge k_0$ with $c_n^{1/n}$ above a given $a<L$. On each arithmetic
progression shifted into the positive tail, the bound $c_{jn+r+k_0}\ge c_n^j\,c_{r+k_0}$ gives
$c_m^{1/m}>a$ for all large $m$.

So the formalization proves the $k$-th-root form of the length conjecture (Chang–Lyons–Ni
Conjecture 1, p. 724, in its tree-reduced form; Boedihardjo–Geng 2023, (1.1); WIAS 2026 Problem 8)
conditionally, for continuous bounded-variation paths in $\mathbb R^d$, in the injective norm and
in the Definition 3.12 norm, with $L$ the length of a shortest path with the same signature, and
under the hypothesis that $c_k>0$ for all large $k$ (or that $L=0$). Without that hypothesis it
proves the limsup form. It does not prove the unconditional conjecture.

## Proof

The complete proof is in [`proof.md`](proof.md). Outline, with $L=\operatorname{length}(\eta)$ and
$B(\alpha)=e^\alpha C_\alpha=\sum_k\alpha^kb_k/k!$, so that $1+\log C_\alpha/\alpha=\log B(\alpha)/\alpha$:

1. *Upper bound.* $b_k\le L^k$ by the ordered-simplex estimate, so $B(\alpha)\le e^{\alpha L}$.
2. *Scalar comparison.* With $c_k=k!\,\|S_k\|_\varepsilon$ (injective norm), $c_k\le b_k$, using
   $F_i=\ell_i\cdot\mathrm{Id}$.
3. *Supermultiplicativity.* The shuffle identity gives $c_pc_q\le c_{p+q}$.
4. *Sharp growth.* $\limsup_kc_k^{1/k}=L$. Suppose it were below some $r<L$. Take a polygon of
   $\eta$ with projected length above $r$, and build a pair of finite measures: the pushforward
   under the projected polygonal sum of an ordered product of coordinate Stieltjes measures,
   weighted by a monomial in prefix-signature coordinates. The marked shuffle identity bounds
   their moment differences by $c_{k+q}\lesssim r^k$. A Cauchy-transform/Poisson-kernel support
   lemma then makes them agree above $r$. But minimality of $\eta$ makes prefix signatures separate
   times modulo constant pieces. So Stone–Weierstrass and a tensor-product detection lemma produce a
   monomial for which they differ above $r$.
5. *Poisson limit.* From 3 and 4, $c_{jn}\ge c_n^j$ with $c_n^{1/n}$ close to $L$; grouping the
   exponential series into blocks gives $\liminf\log B(\alpha)/\alpha\ge L$. With 1 this proves
   $\log B(\alpha)/\alpha\to L$.

## Formalization

The main theorem is `HamblyLyons.poisson_length` in
[`HamblyLyonsPoissonLength/Main.lean`](HamblyLyonsPoissonLength/Main.lean), which also states the
$k$-th-root form:

```lean
theorem poisson_length {d : ℕ} (γ η : BVPath d)
    (hη : IsReducedRepresentative γ η) :
    Tendsto (fun α : ℝ => 1 + Real.log (poissonAverage γ α) / α)
      atTop (𝓝 (length η)) := by
  exact HamblyLyonsPoissonLength.Root γ η hη

theorem limsup_root_length {d : ℕ} (γ η : BVPath d)
    (hη : IsReducedRepresentative γ η) :
    Filter.limsup (fun k : ℕ => Real.rpow (b γ k) (1 / (k : ℝ))) atTop = length η := by
  exact HamblyLyonsPoissonLength.LimsupB γ η hη

theorem root_length_injective {d : ℕ} (γ η : BVPath d)
    (hη : IsReducedRepresentative γ η) (hpos : ∃ k₀ : ℕ, ∀ k, k₀ ≤ k → 0 < c γ k) :
    Tendsto (fun k : ℕ => Real.rpow (c γ k) (1 / (k : ℝ))) atTop (𝓝 (length η)) := by
  exact HamblyLyonsPoissonLength.KthRootC γ η hη hpos

theorem root_length {d : ℕ} (γ η : BVPath d)
    (hη : IsReducedRepresentative γ η) (hpos : ∃ k₀ : ℕ, ∀ k, k₀ ≤ k → 0 < c γ k) :
    Tendsto (fun k : ℕ => Real.rpow (b γ k) (1 / (k : ℝ))) atTop (𝓝 (length η)) := by
  exact HamblyLyonsPoissonLength.KthRootB γ η hη hpos
```

Here `c γ k` is $c_k=k!\,\|S_k(\gamma)\|_\varepsilon$, defined in `Scalar.lean`.

The definitions it uses are in
[`HamblyLyonsPoissonLength/Defs.lean`](HamblyLyonsPoissonLength/Defs.lean), each marked `-- DEF:`:

| Lean | Informal object |
|---|---|
| `Space d`, `Operator d` | $\mathbb R^d$ (`EuclideanSpace ℝ (Fin d)`) and $A=\operatorname{End}(\mathbb R^{d+1})$ with the operator norm |
| `BVPath d` | $\gamma:\mathbb R\to\mathbb R^d$, continuous on $[0,1]$ and `BoundedVariationOn` on $[0,1]$ |
| `length γ` | `(eVariationOn γ.path (Icc 0 1)).toReal`, the Euclidean 1-variation |
| `Tensor d k` | coordinates of $(\mathbb R^d)^{\otimes k}$ in the standard basis, all $d^k$ of them |
| `signatureSum`, `signature` | ordered Riemann–Stieltjes sums on uniform partitions, and their limit (`limUnder`) |
| `operatorEvaluation`, `algebraTensorNorm` | $(F_1\otimes\cdots\otimes F_k)(x)$ and $\|x\|_{\to A}$ (Definition 3.12, `sSup` over $\|F_i\|=1$) |
| `SameSignature`, `IsReducedRepresentative` | equal signatures at every level; minimal length in the signature class |
| `b`, `exponentialAverage`, `poissonAverage` | $b_k$ ($b_0=1$), $\sum_k\alpha^ku_k/k!$ (`tsum`), and $C_\alpha$ |

The proof is a tree of 20 theorems, each with a statement file in `Thm/` closed by
`exact_reverting` (from [`Util.lean`](HamblyLyonsPoissonLength/Util.lean)) against a proof in
`Proof/`, so every statement is checked against the exact type of its proof. The top of the tree is
`HamblyLyonsPoissonLength.Root`. The $k$-th-root theorems `LimsupB`, `KthRootC` and `KthRootB`
follow the same layout and rest on `Root_ScalarGrowth`, `Root_CSupermultiplicative`, `Root_CLeB`
and `Root_BLeLengthPow`. Auxiliary definitions used only inside the proof are in `Scalar.lean`
(the injective norm and the sequence $c_k$), `Localization.lean`, `MarkedShuffle.lean`,
`MarkedRiemannSums.lean` and `PrefixQuadrature.lean`. The theorem names map to sections of
`proof.md`. The development has 56 Lean files (55 modules under `HamblyLyonsPoissonLength/` and
the umbrella `HamblyLyonsPoissonLength.lean`) and about 7,500 lines.

[`HamblyLyonsPoissonLength/Supplement.lean`](HamblyLyonsPoissonLength/Supplement.lean) states
the facts the Scope and Consequence sections rely on:

| Lean | Statement |
|---|---|
| `signature_eq_iterated_stieltjes` | `signature γ k w` is the iterated Stieltjes integral over the ordered simplex |
| `stieltjes_decomposition_exists` | each coordinate's Stieltjes measure on $(0,1]$ is a difference of finite measures |
| `signature_one` | the level-one signature is the increment $\gamma(1)-\gamma(0)$ |
| `norm_increment_le_length` | every path with the signature of $\gamma$ has length $\ge|\gamma(1)-\gamma(0)|$ |
| `segment`, `length_segment` | the segment $t\mapsto x+t\Delta$, of length $|\Delta|$ |
| `segment_isReducedRepresentative` | a segment is its own shortest representative |
| `root_length_of_length_zero` | if the shortest representative has length 0, then $b_k^{1/k}\to0$ |

`#print axioms` reports:

```
'HamblyLyons.poisson_length' depends on axioms: [propext, Classical.choice, Quot.sound]
'HamblyLyons.limsup_root_length' depends on axioms: [propext, Classical.choice, Quot.sound]
'HamblyLyons.root_length_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
'HamblyLyons.root_length' depends on axioms: [propext, Classical.choice, Quot.sound]
'HamblyLyons.signature_eq_iterated_stieltjes' depends on axioms: [propext, Classical.choice, Quot.sound]
'HamblyLyons.stieltjes_decomposition_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
'HamblyLyons.segment_isReducedRepresentative' depends on axioms: [propext, Classical.choice, Quot.sound]
'HamblyLyons.length_segment' depends on axioms: [propext, Classical.choice, Quot.sound]
'HamblyLyons.norm_increment_le_length' depends on axioms: [propext, Classical.choice, Quot.sound]
'HamblyLyons.root_length_of_length_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Checking it

Toolchain `leanprover/lean4:v4.33.0` (file `lean-toolchain`), Mathlib `v4.33.0` (pinned in
`lakefile.toml` and `lake-manifest.json`). With [elan](https://github.com/leanprover/elan)
installed:

```sh
lake exe cache get   # downloads the prebuilt Mathlib for the pinned version
lake build           # builds the library; prints the axioms of the theorems above
```

`lake build` ends by evaluating the `#print axioms` commands at the bottom of `Main.lean` and
`Supplement.lean`. To
re-check it independently, create `Check.lean` containing

```lean
import HamblyLyonsPoissonLength
#print axioms HamblyLyons.poisson_length
#print axioms HamblyLyons.limsup_root_length
#print axioms HamblyLyons.root_length_injective
#print axioms HamblyLyons.root_length
```

and run `lake env lean Check.lean`.

## References

- B. Hambly and T. Lyons, *Uniqueness for the signature of a path of bounded variation and the
  reduced path group*, Annals of Mathematics 171 (2010), 109–167.
  [PDF](https://annals.math.princeton.edu/wp-content/uploads/annals-v171-n1-p02-p.pdf).
  Definition 3.12 (p. 140), Theorem 4 (p. 114), Theorem 7 (p. 137), Theorem 8 (p. 138),
  Theorem 9 (p. 142), Theorem 10 (p. 143), Conjecture 3.14 (p. 143), Corollary 1.6 (p. 115).
- J. Chang, T. Lyons and H. Ni, *Super-multiplicativity and a lower bound for the decay of the
  signature of a path of finite length*, C. R. Math. Acad. Sci. Paris 356 (2018), no. 7, 720–724.
  Theorem 1 and Lemma 1 (p. 722), Theorem 3 (p. 723), Conjecture 1 (p. 724).
  [doi:10.1016/j.crma.2018.05.010](https://doi.org/10.1016/j.crma.2018.05.010)
- J. Chang, T. Lyons and H. Ni, Corrigendum to "Super-multiplicativity and a lower bound for the
  decay of the signature of a path of finite length", C. R. Math. Acad. Sci. Paris 356 (2018),
  no. 10, 987. [doi:10.1016/j.crma.2018.09.009](https://doi.org/10.1016/j.crma.2018.09.009)
- H. Boedihardjo and X. Geng, *A non-vanishing property for the signature of a path*, C. R. Math.
  Acad. Sci. Paris 357 (2019), no. 2, 120–129. Theorem 2 and Corollary 1 (p. 121).
  [doi:10.1016/j.crma.2018.12.006](https://doi.org/10.1016/j.crma.2018.12.006),
  [arXiv:1808.05903](https://arxiv.org/abs/1808.05903)
- H. Boedihardjo and X. Geng, *$\mathrm{SL}_2(\mathbb R)$-developments and signature asymptotics for
  planar paths with bounded variation*, Rev. Mat. Iberoam. 39 (2023), 1973–2006.
  [arXiv:2009.13082](https://arxiv.org/abs/2009.13082)
- T. Lyons and W. Xu, *Hyperbolic development and inversion of signature*, J. Funct. Anal. 272
  (2017), 2933–2955. [arXiv:1507.00286](https://arxiv.org/abs/1507.00286)
- N. Li and X. Gao, *Exact signature tail asymptotics for pure rough paths*, arXiv:2606.30055 (2026).
  [arXiv](https://arxiv.org/abs/2606.30055)
- *Algebraic and Geometric Aspects of Signatures and Rough Analysis: Open Problems*, WIAS Berlin,
  February 2026, Problem 8.
  [PDF](https://www.wias-berlin.de/workshops/SigRA2026/files/AlgGeomSigRA_OpenProblems.pdf)
- M. Fekete, *Über die Verteilung der Wurzeln bei gewissen algebraischen Gleichungen mit
  ganzzahligen Koeffizienten*, Math. Z. 17 (1923), 228–249.

## Unformalized remarks

These remarks are not kernel-checked and are not results of this repository.

- *Removing the positivity hypothesis.* If $L>0$, the signature of $\gamma$ is not trivial, since
  a constant path would otherwise be a representative of length 0; so $\gamma$ is not tree-like
  (Hambly–Lyons, Theorem 4, p. 114). The non-vanishing theorem of Boedihardjo–Geng 2019
  (Theorem 2) would then give $S_k(\gamma)\ne0$, hence $c_k>0$, for all large $k$, and
  `HamblyLyons.root_length` would yield the unconditional $k$-th-root form. Neither cited theorem
  is formalized here.
- *Other norms.* The same squeeze would work for every family of norms $\nu$ with
  $k!\,\|S_k\|_\varepsilon\le k!\,\|S_k\|_\nu\le L^k$, which by Chang–Lyons–Ni (Lemma 1, p. 722)
  and the simplex estimate in the projective norm would cover every reasonable tensor algebra
  norm. Those comparisons are not formalized.
- *The tree-reduced path.* The conjecture's sources state it for a tree-reduced path and its own
  length. Hambly–Lyons name the shortest path in the signature class the tree-reduced path
  (p. 143); the proof of their Corollary 1.6, pp. 166–167, shows that the shortest representative
  has no tree-like piece. Chang–Lyons–Ni's printed Conjecture 1 assumes only finite length $L>0$
  and needs the tree-reduced hypothesis, since a segment followed by its reverse has positive
  length and trivial signature.
