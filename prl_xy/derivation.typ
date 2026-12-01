#set document(title: "Reconstructing planar magnetization from a window of bond lengths")
#set page(paper: "a4", margin: (x: 16mm, top: 17mm, bottom: 18mm), numbering: "1")
#set text(font: "Libertinus Serif", size: 10.8pt, lang: "en")
#set par(justify: true, leading: .68em, spacing: .80em)
#set heading(numbering: none)
#show heading.where(level: 1): it => block(above: 0pt, below: 8pt)[#text(17pt,weight: "semibold")[#it.body]]
#show heading.where(level: 2): it => block(above: 9pt, below: 4pt)[#text(11.6pt,weight: "bold")[#it.body]]
#let cap(body) = block(above: 1pt, below: 9pt)[#set text(size: 9.1pt); #set par(leading: .4em); #body]
#let eq(body) = block(width: 100%, above: 7pt, below: 7pt)[#align(center, body)]

#text(size: 21pt, weight: "semibold")[Reconstructing planar magnetization\ from a window of bond lengths]
#v(3pt)
#text(size: 12pt)[The two-dimensional XY model with a weak algebraic interaction]
#v(10pt)
Can weak long bonds turn algebraic spin correlations into a nonzero magnetization? We construct a local observable that captures the magnetization vector in mean square. At each site it multiplies the transverse spin by a signed sum over a specified range of bond lengths. The lower cutoff grows with system size and the upper cutoff remains small compared with the system. An exact identity for two separated spin rotations makes the construction quantitative. The limiting value of the magnetization at the specified coupling remains open.

#image("figures/fig1_concept.svg", width: 100%)
#cap[*FIG. 1. The physical question and the measurement.* (a) A patch of the periodic square lattice. Arrows denote planar spins. One nearest-neighbour coupling and one longer bond are highlighted. (b) Schematic long-distance alternatives in the low-temperature regime. A slow algebraic decay gives a straight line on logarithmic axes. True long-range order gives a plateau. (c) Nested squares define a rotation profile at each endpoint. Gold segments illustrate sampled bonds. The dashed boxes contain all their endpoints. The profiles are drawn schematically.]

== Model and observable
The lattice is a periodic square of side $L$ with unit lattice spacing and zero field. Count each unordered pair $e=(u,v)$ once, in either orientation. Its coupling is $J_e=K=6/5$ for nearest neighbours and $J_e=g h_e^(-31/8)$ otherwise, where $h_e$ is minimum-image Euclidean distance. The Gibbs density is proportional to $exp(sum_e J_e cos phi_e)$ with $phi_e=theta_u-theta_v$. The reference example has $g=1/100$.

Use $d_infinity$ for minimum-image maximum-coordinate distance and $H_j=sum_(i=1)^j 1/i$ with $H_0=0$. A bump at $xi$ with integer radius $R$ and unit height is
#eq[$ u_xi (v)=(H_R-H_(min(d_infinity (xi,v),R)))/H_R, quad d_xi (e)=u_xi (u)-u_xi (v). $]
For integer cutoffs $1<=b<B$, define a real, signed torque and a complex spin
#eq[$ M_xi=sum_(e: b<h_e<=B) J_e d_xi (e) sin phi_e, quad z_xi=exp(i theta_xi), quad z_xi^w=-i z_xi M_xi. $]
Orientation reversal changes both signs inside the sum. Only angles in the maximum-norm ball of radius $R+B$ around $xi$ enter $z_xi^w$. The factor $-i$ rotates the spin clockwise by a right angle.

#pagebreak()
= What the reconstruction controls
Let $m_L=L^(-2) sum_x z_x$ and $m_L^w=L^(-2) sum_x z_x^w$. For the global observable use the same scales at every site,
#eq[$ R=floor(sqrt(L)), quad b=floor(H_R^2), quad B=ceil(R^(6/5)). $]
*Magnetization theorem.* At fixed finite $K>=0$ and $g>=0$, the mean-square difference obeys
#eq[$ ⟨abs(m_L-m_L^w)^2⟩=O((log L)^(-3/4)). $]
Thus $abs(sqrt(⟨abs(m_L)^2⟩)-sqrt(⟨abs(m_L^w)^2⟩)) -> 0$. A positive squared magnetization along any volume subsequence must also appear in the local observable. For $g=0$ all sampled couplings vanish, and the theorem gives zero thermodynamic magnetization.

*Two-point theorem.* For $r=d_infinity (x,y)$, use the same formulas with $R=floor(sqrt(r))$. Let $F=cos(theta_x-theta_y)$, $S=sin(theta_x-theta_y)$, and $C=⟨F⟩$. Define
#eq[$ P=1/2 ⟨S(M_x-M_y)⟩, quad C_2=⟨S(M_x-M_y)-F M_x M_y⟩. $]
Uniformly over tori with $L>=2r$, the endpoint average satisfies $abs(C-P)=O((log r)^(-3/8))$. The bilinear estimator satisfies $abs(C-C_2)=O((log r)^(-3/4))$. These are absolute bounds. Their logarithmic decay allows an ordering plateau to be transferred between observables. Measuring a small power-law exponent requires finer control.

#image("figures/fig2_result.svg", width: 100%)
#cap[*FIG. 2. Certified finite-size error bounds.* (a) Absolute errors in the linear endpoint average and bilinear reconstruction, at $K=1.2$ and $g=0.01$. The circle marks the first sampled separation where the bilinear ceiling is smaller. (b) Upper bounds on the mean-square difference of the two magnetization vectors at $g=0.01$ and $g=0$. The latter bounds the squared magnetization itself. Both panels use $R=2^k$, $4<=k<=140$, with $r=R^2$ in (a) and $L=R^2$ in (b). Lines join analytical ceilings calculated with outward rational arithmetic.]

At $r=2^20$, the linear and bilinear ceilings are below $0.566$ and $1.282$, respectively. The first reversal on this grid occurs at $r=2^152$, about $5.7 times 10^45$ lattice spacings. Its location depends on the chosen bounds. The graph contains no finite-size estimate of a phase boundary.

#pagebreak()
= Proof of the two-endpoint identity
Write $D_x=sum_v u_x (v) partial_(theta_v)$, $A_x=sum_e J_e d_x (e) sin phi_e$, and $X=A_x-M_x$. The corresponding omitted torque at $y$ is $Y=A_y-M_y$. Define the mixed derivative of the full torque by
#eq[$ T=D_y A_x=D_x A_y=sum_e J_e d_x (e) d_y (e) cos phi_e. $]
Both bumps are positive on their supports and have unit height. Thus $D_x (theta_x-theta_y)=1$ and $D_y (theta_x-theta_y)=-1$ for separated endpoints. For every smooth periodic test function $f$, a change of variables in the angular integral gives the Ward identity
#eq[$ ⟨D_x f⟩=⟨f A_x⟩. $]
Assume $2(R+B)<r$. The two measured neighbourhoods are disjoint. Hence $D_x M_y=D_y M_x=0$, although the Hamiltonian still contains bonds linking the supports of the two bumps.

Apply the Ward identity to $S$ at $x$, to $F X$ at $y$, and to $F M_y$ at $x$. This gives the three exact equations
#eq[$ ⟨F-S A_x⟩ &= 0, \
      ⟨S X+F T-F X A_y⟩ &= 0, \
      ⟨-S M_y-F M_y A_x⟩ &= 0. $]
Add the first two and subtract the third. The linear terms in the two omitted torques cancel. Collecting the remaining terms gives
#eq[$ C-C_2=⟨F(X Y-T)⟩
     = op("Re") ⟨(z_x-z_x^w) overline((z_y-z_y^w))⟩. $]
The second equality follows by expanding $(1+i M_x)(1-i M_y) exp(i(theta_x-theta_y))$. The mixed derivative $T$ accounts for bonds directly linking the two active regions.

== Bounding signed torques
For real edge coefficients $d_e$ put $A(d)=sum_e J_e d_e sin phi_e$. Add a real bond phase $s d_e$ inside every cosine of the Gibbs density. Expanding $exp(J_e cos phi_e)$ in its Fourier series gives nonnegative coefficients for $J_e>=0$. Integration keeps closed integer currents. Each term in the real part of the shifted partition function is bounded by its value at $s=0$. The second derivative at that maximum gives
#eq[$ ⟨A(d)^2⟩<=sum_e J_e d_e^2 ⟨cos phi_e⟩<=sum_e J_e d_e^2. $]
The same positivity gives $⟨cos(2(theta_x-theta_y))⟩>=0$, hence $⟨S^2⟩<=1/2$. All derivatives act on smooth functions on a compact finite product of circles.

#pagebreak()
= Explicit square-lattice constants
Suppose $r>2(R+B)$ and $R<=floor(L/2)$. Let $E$ bound the omitted energy $sum_(e: h_e<=b " or " h_e>B) J_e (d_x (e))^2$ at either endpoint, and let $G(r)$ bound $sum_e J_e abs(d_x (e)d_y (e))$. Cauchy–Schwarz applied to the preceding identity yields
#eq[$ abs(C-C_2)<=E+G(r). $]
Also $C-P=1/2⟨S(X-Y)⟩$. Applying the torque inequality to the *difference* of the two omitted coefficient fields gives $⟨(X-Y)^2⟩<=2E+2G(r)$. Therefore
#eq[$ abs(C-P)<=1/2 sqrt(E+G(r)). $]

Write $a=H_R u_x$ and let $c_sigma=8/sigma (2 sqrt(2))^sigma$, $sigma=15/8$. With the lattice sum taken on $ZZ^2$, define
#eq[$ U_R &=8H_R-4 sum_(j=1)^R j^(-2), quad S_1=2R^2-2R+H_R, \
 V_R &=2R^2-6R+4H_R+H_R^2, \
 D_b &= K+g/4 sum_(z: 1<abs(z)<=b) abs(z)^(-31/8) norm(z)_1^2. $]
Finite-volume constants valid at both endpoints are
#eq[$ E_R=(D_b U_R+c_sigma g B^(-sigma) V_R)/H_R^2, quad
 G_R (r)=g S_1^2/(H_R^2 (r-2R+2)^(31/8)). $]
To obtain these, expand $a$ as $sum_(j=1)^R bold(1)_(B_(j-1)(x))/j$. The ball of radius $j-1$ contains $(2j-1)^2$ sites. Summing the indicator expansion and its square gives $sum_v a(v)=S_1$ and $sum_v a(v)^2=V_R$. In the squared sum each pair of indicators contributes the smaller ball. At most $8j-4$ nearest-neighbour bonds cross its boundary, with field difference $1/j$. Their squared differences sum to at most $U_R$ over all boundaries.

Square symmetry splits the nearest-neighbour energy evenly between the axes. Along a coordinate path of length $norm(z)_1$, Cauchy–Schwarz and translation give $sum_v (a(v+z)-a(v))^2<=norm(z)_1^2 U_R/2$. Each unordered bond costs half the oriented displacement sum. This gives $D_b U_R$. For longer omitted bonds, nonnegativity of $a$ gives $(a(u)-a(v))^2<=a(u)^2+a(v)^2$. The row sum over $h>B$ is at most $c_sigma g B^(-sigma)$. At most $8m$ displacement vectors have maximum norm $m$, and $h>B$ requires $m>B/sqrt(2)$. Integrating the resulting decreasing series proves the far-energy term. Finally, a bond active at both ends joins the two positive supports and has length at least $r-2(R-1)$. Summing the product of its endpoint fields gives $G_R (r)$.

For the stated cutoffs, $D_b=O(K+g b^(1/8))$, $U_R=O(H_R)$, and $V_R=O(R^2)$. The dominant upper bound is $O(H_R^(-3/4))$. This proves both pointwise error rates as $H_R$ grows proportionally to $log r$.

#pagebreak()
= From pair correlations to a magnetization vector
Now set $R=floor(sqrt(L))$ and use this common radius at every site. Define the complex residual $v_x=z_x-z_x^w=z_x (1+i M_x)$. The mean-square error is exactly the ordered pair average of $op("Re")⟨v_x overline(v_y)⟩$. For a far pair use the two-endpoint identity. For a near pair Cauchy–Schwarz and translation invariance give
#eq[$ abs(⟨v_x overline(v_y)⟩)<=⟨abs(v_x)^2⟩=1+⟨M_x^2⟩<=1+W_R, quad W_R=32g B^(1/8) U_R/H_R^2. $]
The last inequality uses only the retained bonds, all longer than one lattice spacing. Bound $norm(z)_1^2<=2abs(z)^2$, count $8m$ vectors per square shell, and use $sum_(m<=B)m^(-7/8)<=8B^(1/8)$.

Let $p=min(1,(4(R+B)+1)^2/L^2)$, the exact fraction of ordered pairs with maximum-norm distance at most $2(R+B)$. For a remaining pair, $r-2R+2>=2B+3$. Consequently
#eq[$ ⟨abs(m_L-m_L^w)^2⟩ <= p(1+W_R)+(1-p)(E_R+g S_1^2/(H_R^2 (2B+3)^(31/8))). $]
The near-pair bound $1+W_R$ itself also holds for the full average. Figure 2 uses the smaller of the two ceilings. At $g=0$ the local observable vanishes identically and $⟨abs(m_L)^2⟩<=1$ provides the corresponding cap.

For large $L$, $p=O(L^(-4/5))$ and $p W_R=O(L^(-29/40)/H_R)$. The far contact term is $O(g R^(-13/20)/H_R^2)$. These powers leave $E_R=O((log L)^(-3/4))$ as the leading upper bound. The triangle inequality in $L^2$ then transfers the root-mean-square magnetization. This proof uses finite tori throughout and requires no choice of a symmetry-broken infinite-volume state.

== Range of decay powers
For a tail $g h^(-2-sigma)$ with $0<sigma<2$, the same argument gives $D_b=O(K+g b^(2-sigma))$. Choose $b=floor(H_R^p)$ with $0<p<1/(2-sigma)$, $B=ceil(R^nu)$ with $nu>2/sigma$, and $R=floor(L^gamma)$ with $0<gamma<2/((4-sigma)nu)$. The near-pair weight times its moment then vanishes as a power of $L$. The contact term also vanishes since $nu(2+sigma)>4$. The resulting mean-square bound is $O((log L)^(-1+p(2-sigma)))$. The figure uses a single set of cutoffs to make the physical quantities comparable throughout.

== What remains to decide the phase
The theorem identifies a window of bonds carrying the global order parameter. The magnitude of $⟨abs(m_L^w)^2⟩$ at fixed positive $g$ can still tend to zero or approach a positive subsequential limit. A proof of a quasi-ordered phase also needs a slow algebraic correlation law, beyond a zero-magnetization statement.

#pagebreak()
= Verification and numerical evaluation
In Lean 4, coordinatewise periodicity makes the real torus integral invariant under a rotation along an arbitrary site field. Differentiation under the integral gives #raw("wardIntegral"). Three applications to the physical XY density give #raw("twoEndpointIdentity"), including the direct contact term. This uses the two endpoint drops and the vanishing of the opposite-probe derivatives. Given moment bounds, #raw("remainderBound") controls the remainder. Given the near and far pair bounds, #raw("meanSquareFromPairs") proves the finite-volume averaging step. The lattice shell estimates, positivity argument for the torques, and asymptotic rates are derived analytically above.

As a separate check, use a square with four sites at $K=1.2$, $g=0.01$, counting each unordered pair once. Place the sources at opposite corners. Take unit single-site bumps and retain one nearest-neighbour bond at each end, choosing disjoint bonds. This tests the finite-graph identity with nonzero contact even though the tiny square cannot realize the growing windows. Fix one spin and integrate the remaining three angles on independent grids of 23 and 31 points per angle. In both cases
#eq[$ C=0.472477573, quad P=0.235650556, quad C_2=0.49081587. $]
The directly integrated remainder $⟨F(X Y-T)⟩$ is $-0.01833830$. The code verifies the unrounded identity to $3 times 10^(-13)$ and repeats it with unequal couplings and with the direct contact removed. Complete sums on tori of sides 23, 32, and 39 also check the bump constants, energy and contact ceilings, and the near-pair count.

== Arithmetic behind Figure 2
Every plotted ceiling is rounded upwards. The integer fifth root determines $B=ceil(R^(6/5))$. Harmonic sums up to $N=min(R,1024)$ are rational. For larger $R$, trapezoidal integration of $1/x$ from $N$ to $R$ encloses $H_R-H_N$ between $log(R/N)-(1/N-1/R)/2$ and this value plus $(N^(-2)-R^(-2))/8$. The error follows by integrating the second derivative against the nonnegative trapezoidal kernel, bounded by $1/8$ on each unit interval. The positive series for $log 2=2 op("artanh")(1/3)$ encloses the logarithm. The endpoints of the resulting interval give the same $floor(H_R^2)$ for every plotted row.

For $m_0=min(b,32)$, sum the full square $norm(z)_infinity<=m_0$ excluding $abs(z)<=1$. Bound the remaining contribution to $D_b$ by $32g(b^(1/8)-m_0^(1/8))$. Integer eighth and sixteenth powers give outward rational enclosures of the kernel and $c_sigma<192/5$ bounds the far-tail coefficient. This procedure deliberately includes excess positive terms at the edge of the cutoff. No spin configurations, noisy fits, or extrapolated plateaus enter the plotted numbers.

== Relation to the long-range XY literature
Giachetti et al. predicted an intermediate quasi-ordered regime for $7/4<sigma<2$. Large-volume simulations and subsequent spin-wave and vortex calculations have reached different conclusions about the phase diagram. Here the weak tail is independently tunable at fixed nearest-neighbour coupling. The reconstruction applies on either side of a possible ordering transition.

#cap[#link("https://doi.org/10.1103/PhysRevLett.127.156801")[G. Giachetti et al., Phys. Rev. Lett. *127*, 156801 (2021).] #linebreak()
#link("https://doi.org/10.1103/yghs-p5mg")[D. Yao et al., Phys. Rev. B *112*, 144429 (2025).] #linebreak()
#link("https://doi.org/10.1103/9y2v-ybdb")[L. Walther, J. Willsher, and J. Knolle, Phys. Rev. Lett. *136*, 227102 (2026).] #linebreak()
#link("https://arxiv.org/abs/2610.10171")[G. Giachetti, arXiv:2610.10171 (2026).]]
