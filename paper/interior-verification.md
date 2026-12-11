# Formal supplement to section 4 of the geometric derivative note

Bowen Zuo's November 2026 manuscript, section 4, gives a positive mean-square limit at each fixed interior point. This supplement formalizes that published statement and its failure-of-little-o corollary. The auxiliary extension classification below specifies the exact meaning of the analytic input for all real parameters. The original manuscript PDF and TeX retain their published bytes. No claim of priority is made for the pole argument or the limit.

## Quantities in section 4

Let P_n(t) = Σ_{k=0}^n k! S(n,k) t^k with the Stirling numbers of the second kind. Put ℓ = log |(1+t)/t|, a = ℓ+iπ and R = |a|. For n≥1 set J_m = (a^(m+1)+conj(a)^(m+1))/R^(m+1), D_n = t(1+t)^2 P'_n(t) R^(n+2)/(n! n), and E_n = D_n−J_(n+1). The integer powers in J_(n+1) have exponent n+2. The real exponent in the implementation of D_n applies to R² and has value (n+2)/2. At each fixed −1<t<0 the ordinary positive Cesàro average of (n E_n)^2 for n=1,…,N tends to 2[(1−tℓ)^2+π²t²] > 0. Thus n E_n does not tend to zero at that point.

The moving-window two-term repair in section 3 retains its explicit hypothesis from the original authors’ Theorem 4. Uniform compact-interval rates are outside the formal claims of this supplement.

## The specified analytic germ

Over ℂ put D(z)=1+t−t exp(z) and B(z)=1/D(z)+(1+t)⁻¹[(z−a)⁻¹+(z−conj(a))⁻¹]. An extension means that there exist a real nonnegative ρ>R and H:ℂ→ℂ differentiable within the closed disk |z|≤ρ at every point of that disk, which agrees with B on some neighborhood of zero. Only germ equality is required. Lean totalizes inverses by 0⁻¹=0 and has Real.log 0=0. With those conventions the extension exists exactly for −1≤t<0.

In the strict interior the zeros of D are ℓ+(2k+1)iπ. At the two nearest roots D′=−(1+t). The matching residues cancel and the disk with radius √(ℓ²+4π²) lies inside the next pair. At t=−1 the correction coefficient vanishes and H=exp(−z). At t=0 the generating function is 1 and the added fractions create poles at ±iπ. If t<−1 or t>0 the real zero ℓ of D lies strictly inside R, away from the subtracted pair. Clearing denominators and using the identity theorem on the open disk yields a contradiction there. The all-real classification pertains to this exact germ. The limit is stated for strict interior points only.

## Correspondence with source

GeometricGeneratingSeries identifies the Stirling exponential generating function and its denominator. GeometricPoleBound defines B, the extension predicate and the coefficient estimate from a witness. GeometricSection4 transfers the estimate to the ordinary-derivative remainder and computes the square mean and positivity. GeometricCesaro uses precisely 1,…,N. GeometricExtension supplies the witnesses, rules out the complementary parameters, and derives the unconditional limit. GeometricInteriorConsequences gives the unconditional pointwise obstruction. All files are in formal/. The definition printedError and its normalization identity are in OrderedPartitions/GeometricPrintedStatement.lean.
