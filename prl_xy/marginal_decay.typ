#set document(title: "Algebraic correlation bounds in the two-dimensional XY model with inverse-fourth-power interactions")
#set page(paper: "a4", margin: (x: 18mm, top: 17mm, bottom: 17mm), numbering: "1")
#set text(font: "Libertinus Serif", size: 11.3pt, lang: "en")
#set par(justify: true, leading: .68em, spacing: .80em)
#set heading(numbering: none)
#show heading.where(level: 2): it => block(above: 8pt, below: 4pt)[#text(11.8pt, weight: "bold")[#it.body]]
#let eq(body) = block(width: 100%, above: 5pt, below: 5pt)[#align(center, body)]
#let ref(url, body) = link(url)[#text(fill: rgb("#226B9D"))[#body]]

#text(21pt, weight: "semibold")[Algebraic correlation bounds in the two-dimensional XY model with inverse-fourth-power interactions]
#v(3pt)
#text(10pt, style: "italic")[Working derivation · 1 December 2026]
#v(5pt)

Planar unit spins occupy a periodic square lattice of side $L$. The zero-field Gibbs weight is $exp(sum_e J_e cos(theta_i-theta_j))$, with each unordered bond counted once. The nearest-neighbour coupling is $K$ and the remaining bonds have $J_e=g h_e^(-4)$, where $h_e$ is the minimum-image Euclidean distance. Both couplings include inverse temperature. Write $C_L (x,y)=angle.l cos(theta_x-theta_y) angle.r$ and $m_L=L^(-2)sum_x exp(i theta_x)$.

#image("figures/fig_marginal_concept.svg", width: 100%)
#block(above: 1pt, below: 7pt)[#set text(size: 9.6pt); #set par(leading: .48em)
*FIG. 1. How a long bond responds to a twist.* *(a)* The shaded square shell selects the displacements at $m=2$. The example bond joins $0$ to $z=(3,2)$ with coupling $g/abs(z)^4$. The arrows show two spins with relative angle $phi$. The horizontal projection $z_1$ sets the angle increment under a uniform twist. *(b)* The compact bond energy $1-cos phi$ has curvature $cos phi$, which changes sign. The quadratic energy $phi^2/2$ has unit curvature.]

== What the marginal tail permits
For every fixed finite $K,g>=0$ there are constants $A<infinity$ and $alpha>0$, uniform in the square size and the separation, such that
#eq[$ abs(C_L (x,y)) <= A (1+d_infinity (x,y))^(-alpha). $]
Consequently $angle.l abs(m_L)^2 angle.r=O(L^(-alpha))$ with $alpha$ chosen below 2. This excludes a thermodynamic tail $C(r) tilde c(log r)^(-eta)$ for $c,eta>0$. In the low-temperature regime $K>=K_c^"nn"$, ferromagnetic monotonicity and the nearest-neighbour lower bound also give $C(r)>=c'/(1+r)$ in periodic thermodynamic limits. The exact exponent and the transition temperature remain open. #ref("https://arxiv.org/abs/2110.09465")[van Engelenburg & Lis, Theorem 1(ii).]

For $g>0$, a weaker lower bound holds at every finite $K$. Keep just the direct bond $u=g r^(-4)$ and apply ferromagnetic monotonicity. Its correlation is at least $u exp(-u)/2$, as follows by averaging $cos phi sinh(u cos phi)>=u cos^2 phi$ over the angle and bounding the partition function by $exp u$. Together the bounds imply $log[-log C(r)]=log log r+O(1)$.

The older marginal correlation bound is logarithmic. A more general result for continuous planar spin interactions assumes a tail exponent strictly greater than four. Recent simulations and spin-wave theory propose a logarithmic low-temperature phase at exponent four, making the thermodynamic decay law a direct test. #ref("https://www.numdam.org/item/AIHPA_1984__40_1_85_0/")[Messager et al., Theorem 1(c)] · #ref("https://arxiv.org/pdf/1309.2432")[Gagnebin & Velenik, §§1.2 and 1.4] · #ref("https://arxiv.org/html/2609.39267v2")[Pan et al., Table 1 and Eqs. (28)–(30).]

For classical unit-vector spins with bilinear ferromagnetic exchange, projecting onto a fixed spin plane gives the same correlation upper bound for every $N>=2$ on periodic squares (Supplement).

#pagebreak()
#text(17pt, weight: "semibold")[Two observables at the marginal interaction]
#v(5pt)

Apply a uniform twist along the first coordinate. Each bond in a shell contributes its curvature multiplied by its coupling and by the squared projection $z_1^2$. For $g>0$ define
#eq[$ D_L (m)=1/(2g log 2) sum_(m<norm(z)_infinity<=2m) J_(0z) z_1^2 angle.l V''(theta_0-theta_z) angle.r. $]
The factor $1/2$ counts unordered pairs per site. Dividing by $log 2$ gives the contribution per unit logarithmic length, and $L>4m$ ensures the entire shell fits in the periodic square.

For axial separation $r>1$, set $s_L (r)=frac(-log C_L (r), log r)$. In the thermodynamic limit the power bounds give $0<alpha<=liminf s(r)<=limsup s(r)<=4$ for every fixed $g>0$. The harmonic model has $s(r)->0$ because its stiffness scales as $abs(k)^2 log(1/abs(k))$ and $-log C(r)$ grows as $log log r$. Thus $P(r)=frac(log[-log C(r)],log log r)$ tends to 1 in the compact model and 0 in the harmonic model.

#image("figures/fig_marginal_shell.svg", width: 100%)
#block(above: 1pt, below: 7pt)[#set text(size: 9.6pt); #set par(leading: .48em)
*FIG. 2. Long-bond curvature and spin correlations on a $128 times 128$ torus.* The formulas above the axes give the analytic large-distance results. Symbols show the compact model at $g=0.01$ and the four $K$ values labelled in (a). *(a)* The dashed curve is the exact harmonic shell sum. *(b)* Dashed curves use the Gaussian covariance at matching $K,g,L$. Bars give pointwise 95% Student intervals over 12 independent chains, transformed through the logarithm in (b). Most bars are smaller than a symbol.]

In the harmonic model, exchanging lattice coordinates replaces $z_1^2$ by $abs(z)^2/2$ inside the shell sum. On a square perimeter $norm(z)_infinity=n$ the total inverse-square weight is $2/n^2+8sum_(j=1)^n (n^2+j^2)^(-1)=2pi/n+O(n^(-2))$. Summing from $m+1$ to $2m$ gives $D^"harm" (m)=pi/2+O(1/m)$. In the compact model the additional factor $C_L (0,z)$ bounds the shell by $O(m^(-alpha))$, uniformly in $L>4m$.

The compact dyadic sum is finite uniformly in $L$. This bounds the helicity modulus from above because its other term subtracts the spin-current variance. The finite-volume data illustrate the size of the harmonic approximation error. The asymptotic bounds follow from the contour argument.

== Approaching the boundary
For $J_e=g h_e^(-4+delta)$, $0<delta<=1/8$, fix $G>g>0$ and cap all trial radii at $M=(G/g)^(1/delta)$. The Hamiltonian includes the bonds beyond $M$. Their costs remain bounded since the probes have finite support and $g M^delta=G$. Sending $L$ to infinity first gives
#eq[$ limsup_(L->infinity) angle.l abs(m_L)^2 angle.r <= A(K,G) exp(-alpha(K,G) log(G/g)/delta). $]
At $K=1.2$, $g=0.01$ and $delta=1/8$, the choice $G=0.04$ gives $M=65 thin 536$. The phase at this fixed point remains open.

#pagebreak()
#text(17pt, weight: "semibold")[Why three complex rotations suffice]
#v(5pt)

For a real field $a$ in radians set $c_a (e)=cosh(a(i)-a(j))-1$. Shifting the angular contour and integrating the derivative of the log partition function gives the finite-graph bound
#eq[$ abs(C_J (x,y))<= exp(-a(x)+a(y)+ integral_0^1 sum_e J_e c_a (e) C_(J(1+t c_a)) (e) dif t). $]
Dropping the thermal correlation in favour of its upper bound 1 gives the bare version. Apply the thermal estimate twice, then the bare estimate to the doubly tilted positive measure. This order matters because an earlier tilt strengthens some bonds.

== A seed bound that survives both tilts
Write $H(r)=1+log(max(1,r))$. Centre a peak at each of the two sources of a measured bond. For the outer field $a$, subtract the two profiles $[log R-log(max(1,r))]_+$ and multiply by $b<=1/6$. The middle and inner fields use $[log H(R)-log H(r)]_+$ with amplitudes 1 and $epsilon$. At $sigma=2$ each field can use its own full source separation $R=max(1,h)$. The moment estimates allow the two supports to overlap.

For displacement $z$ of length $h$, put $t=min(h,R)$. On summing over starting sites the log-log cost for a unit-amplitude field has $ell^m$ norm at most $C t^(2/m)/H(t)^2$ for $m=2,3$. For a logarithmic field the bound is $C b^2 t^(2/m)$. The inner cost scales by at most $epsilon^2$ on every bond. Hölder's inequality then makes every term containing the inner field and an earlier field summable against $h^(-4)$. The constants are uniform even when all the sources coincide.

The bare inner term costs at most $U+B Gamma epsilon^2 log H(R)$ when the ordered weights obey $J_e<=Gamma max(1,h_e)^(-4)$. One may take $Gamma=K+g$. For $h<=R$, sites outside distance $2h$ contribute at most $C h^2 sum_(j>=0) (H(h)+j log 2)^(-2)<=C' h^2/H(h)$. The sites inside $2h$ cost $O(h^2/H(h)^2)$. Summing over displacements produces $log H(R)$. Choosing $epsilon=(1+B Gamma)^(-1)$ leaves a positive exponent $p_0=2 epsilon-B Gamma epsilon^2=epsilon+epsilon^2$. Correlations after both tilts are bounded by $C H(h)^(-p_0)$.

== Two successive improvements
For the middle field the extra weight changes the shell sum to $sum_(j>=0)(1+j)^(-1-p_0)<infinity$. Its cost stays bounded. Its sources supply $2 log H(R)$, so correlations with the outer tilt still present obey $C H(h)^(-2)$. The outer field now costs at most $D b^2 (1+log R)$ because $sum_(j>=0)(1+j)^(-2)$ converges. Its sources supply $2b log R$. Choosing $b=min(1/6,(1+D)^(-1))$ gives the claimed positive power.

== Verification
The Lean proof at $sigma=2$ starts from the finite angular integral. It constructs all three fields, sums their costs on the periodic square, and proves the algebraic bound for every nonnegative array satisfying a common inverse-fourth-power bound. For the physical Hamiltonian it proves both $abs(C_L) (log r)^eta -> 0$ along every sequence with $r->infinity$ and $angle.l abs(m_L)^2 angle.r (log L)^eta -> 0$ as $L->infinity$, for every fixed $eta>0$. The capped-field estimate at $sigma<2$ is derived on paper.

For Fig. 2, six chains started with aligned spins and six with independent random angles at each $K$. Each chain discarded 24,000 single-cluster updates and recorded 1,536 configurations four updates apart. Fourier estimators average over translations and both lattice axes. Four-spin angular quadrature checked the compact sampler, and direct covariance inversion checked the Gaussian calculation.

#pagebreak()
#text(17pt, weight: "semibold")[Supplemental derivation]
#v(4pt)
== Periodic images of the long-range interaction
Let $z$ be a nonzero minimum-image displacement on a square torus of side $L>=3$. Put $h=abs(z)$ and $s=4-delta$. Periodising the infinite-lattice kernel gives
#eq[$ W_(L,s) (z)=sum_(p in ZZ^2) abs(z+L p)^(-s). $]
The term $p=0$ is $h^(-s)$. There are exactly $8j$ image vectors with $norm(p)_infinity=j>=1$, and every corresponding distance is at least $L(j-1/2)>=L j/2$. Since $h<=L/sqrt(2)$, integral comparison of the positive series gives
#eq[$ h^(-s) <= W_(L,s) (z) <= c_s h^(-s), quad c_s=1+8 dot 2^(s/2) (1+frac(1,s-2)), quad s>2. $]
At $s=4$ the factor is 49. With an independent nearest-neighbour coupling $K$, images of the microscopic bonds longer than one can add at most $48g$ to a nearest-neighbour bond. Terms whose ends project to the same spin are constants in the energy. Ferromagnetic correlation monotonicity thus gives
#eq[$ 0<= C_L^"per" (x,y;K,g)<=C_L^"min" (x,y;K+48g,49g). $]
At $s=4$ the bond estimates also supply the hypothesis of the Lean theorem directly. The ordered weights include a factor of one half, so $Gamma=max(K+48g,49g)/2$ works for every $L>=3$. For $0<=delta<=1/8$ the image factor is at most 51. Comparing at $K+50g$ and $51g$, and replacing the proof budget $G$ by $51G$, preserves $(G/g)^(1/delta)$ for $delta>0$. #ref("https://doi.org/10.1007/BF01646537")[Ginibre, Commun. Math. Phys. 16, 310–328 (1970).]

== Coupling normalisation
Pan, Fan and Deng fix the non-nearest-neighbour sum per spin at $4J_"LR"$. At $sigma=2$, minimum-image weights give $g=b_L J_"LR"$ with $b_L=4/(sum_(h>1) h^(-4))$. For $L>=3$ the four diagonal displacements contribute 1 to the denominator, so $b_L<=4$ uniformly. At $L=128$ the sum is 2.0261843173. Our $g=0.01$ corresponds to $J_"LR"=0.0050654608$ when both couplings include inverse temperature. An image-summed kernel uses its own normalising sum. #ref("https://arxiv.org/html/2609.39267v2#S4")[Pan et al., Eqs. (28)–(30).]

== A finite-size test using the magnetization
Write $r_(i j)=max(1,h_(i j))$ and take $0<alpha<=1$ in the two-point bound $A/r_(i j)^alpha$. For each source $i$, the lattice disc estimate gives $sum_(j:r_(i j)<=2L)(1+L/r_(i j))<=1000L^2$. Inside the disc, $(L/r_(i j))^alpha<=1+L/r_(i j)$, and outside it the weight is at most one. The squared magnetization is the average of the two-point function over all ordered pairs, hence
#eq[$ angle.l abs(m_L)^2 angle.r = L^(-4) sum_(i,j) C_L (i,j) <= 1001 A L^(-alpha). $]
This bound excludes the finite-size law $angle.l abs(m_L)^2 angle.r tilde c(log L)^(-eta)$ with $c,eta>0$. It applies to the same observable used in the simulations of Pan et al. #ref("https://arxiv.org/html/2609.39267v2#S4")[Pan et al., Sec. IV, Eq. (31) and discussion following Eq. (32).]

== Projection of a classical vector spin
The same $A(Gamma),alpha(Gamma)$ bound the zero-field dot-product correlation for classical unit $O(N)$ spins, for every $N>=2$. Write $S_i=(rho_i cos theta_i,rho_i sin theta_i,u_i)$. Under the product spherical reference measure, fixing all $u_i$ leaves independent uniform angles, with $rho_i^2=1-abs(u_i)^2$. A zero-radius site may be assigned any angle. In the Gibbs measure the conditional angular coupling is $J'_(i j)=J_(i j) rho_i rho_j$. It obeys the same inverse-fourth-power bound for every choice of $u$. This is the standard XY embedding for bilinear exchange. #ref("https://arxiv.org/abs/hep-lat/9604015")[Mendes, Pelissetto & Sokal, Sec. 2.]

Let $P$ project onto the first two components. Averaging the conditional XY bound gives
#eq[$ abs(angle.l P S_i dot P S_j angle.r)<= A r_(i j)^(-alpha) angle.l rho_i rho_j angle.r. $]
Rotational invariance gives $angle.l P S_i dot P S_j angle.r=(2/N)angle.l S_i dot S_j angle.r$ and $angle.l rho_i^2 angle.r=2/N$. Since $2rho_i rho_j<=rho_i^2+rho_j^2$, the factor $2/N$ cancels. This proves the claim on periodic squares, including the classical Heisenberg case $N=3$. The sphere averaging in this corollary is a paper derivation.
