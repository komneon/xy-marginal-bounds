# 二维 XY 模型在弱长程耦合下的磁化平方上界

后续推导将这里的 \(1.41848\ldots\) 提高到 \(10.4715478\ldots\)，并在零耦合处控制了一类四自旋连通项。下文保留单次和两次复平移的证明与模拟记录。[九次复平移与四自旋响应](xy_iterated_twists.md)

取周期方格、格距 1、无外场。无向键各计一次。最近邻的无量纲铁磁耦合为 \(K=6/5\)，其余键为 \(g\,r^{-2-\sigma}\)，其中 \(r\) 是最小镜像欧氏距离，\(\sigma=15/8\)。令

\[
 C_{g,L}(x)=\langle\cos(\theta_0-\theta_x)\rangle,\qquad
 M_L=L^{-2}\sum_x(\cos\theta_x,\sin\theta_x),\qquad
 Q(g)=\limsup_{L\to\infty}\langle |M_L|^2\rangle.
\]

对这个完整余弦模型，下面的纸笔推导给出与 \(g\) 无关的有限常数 \(A\)，使

\[
       Q(0)=0,\qquad Q(g)\le A g^{p}\quad(0<g\le1),\qquad
       p=1.4184762\ldots>7/5 .
\]

指数的精确定义见式 (11)。它约束磁化平方从零增长的速度。特别地，\(Q(g)/g^{7/5}\to0\)。正阈值和任意小正耦合下存在更弱的磁化均与此界相容。推导使用两次 McBryan–Spencer 复平移。第一次给出较弱的界

\[
       Q(g)\le A_1 g^{\,10/(3\pi)} \quad(0<g\le1),\qquad
       \lim_{g\downarrow0} Q(g)/g=0. \tag{1}
\]

式 (1) 中的指数约为 1.06103。第二次平移估计真实 Gibbs 测度中长键两端的关联，在正耦合下改进了这个指数。复平移和长程关联上界均有早期研究，这里所给弱耦合不等式的优先权仍待核查。[McBryan 与 Spencer](https://doi.org/10.1007/BF01609854) · [Messager、Miracle-Solé 与 Ruiz](https://www.numdam.org/item/AIHPA_1984__40_1_85_0/)

## 有限体积的复平移

记 \(J_e\) 为键 \(e=\{u,v\}\) 的耦合，\(\nabla_e a=a_u-a_v\)，\(Z(J)\) 为配分函数。积分 \(e^{i(\theta_0-\theta_x)}\exp(\sum_eJ_e\cos\nabla_e\theta)\)。逐个把积分变量平移到 \(\theta_u+i a_u\)。被积函数整解析且具有 \(2\pi\) 周期，矩形轮廓的两条竖边抵消。对平移后的积分取模，得到

\[
 |C_{g,L}(x)|
 \le e^{-(a_0-a_x)}
    \frac{Z\bigl((J_e\cosh\nabla_e a)_e\bigr)}{Z(J)}
 \le \exp\!\left[-(a_0-a_x)+\sum_eJ_e(\cosh\nabla_e a-1)\right]. \tag{2}
\]

最后一步只用 \(J_e\ge0\) 和 \(\cos\nabla_e\theta\le1\)。角反射对称性给出复关联的虚部为零。下面先从右端推导式 (1)，再返回中间的配分函数之比。

## 最近邻代价的系数

把晶格嵌在边长 \(L\) 的平坦环面上。取实数 \(R\ge1\)，要求 \(L\ge8R+8\)，且两测量点的环面欧氏距离至少 \(4R+4\)。令

\[
 \ell_R(z)=\log\frac{R}{\max(1,\min(R,|z|))},\qquad
 a_z=\lambda[\ell_R(z-s)-\ell_R(z-x-s)],\qquad
 \lambda=\frac{1}{2\pi K}=\frac{5}{12\pi}.
\]

距离取环面距离。平移 \(s\) 均匀取在原点的单位方格 \([-1/2,1/2]^2\)。两个峰的中心与各自测量点的距离小于 1，因此每个 \(s\) 都给出 \(a_0-a_x=2\lambda\log R\)。两峰的支集之间隔开超过一个格距，任一最近邻键至多受到一个峰影响。

对 \(s\) 求平均可保留欧氏梯度的系数 \(2\pi\)。用 \(D_i f(z)=f(z+e_i)-f(z)\) 表示差分。单位方格平移铺满环面，沿每条单位线段的微积分基本定理和 Jensen 不等式给出

\[
 \mathbb E_s\sum_{z,i}|D_i\ell_R(z-s)|^p
 =\sum_{i=1}^2\int_{\mathbb T_L^2}|D_i\ell_R(t)|^p\,dt
 \le \sum_{i=1}^2\int_{\mathbb T_L^2}|\partial_i\ell_R(t)|^p\,dt,\qquad p=2,4.
\]

该截断函数是 Lipschitz 函数。对 \(p=2\)，最右端等于
\(2\pi\int_1^R r^{-1}dr=2\pi\log R\)。对 \(p=4\)，它至多是
\(2\pi\int_1^R r^{-3}dr\le\pi\)。又有 \(|D_i\ell_R|\le1\)。在 \(|b|\le1\) 上，
\(\cosh(\lambda b)-1\le\lambda^2b^2/2+\lambda^4\cosh(\lambda)b^4/24\)。
故两个峰合计的最近邻代价满足

\[
 \mathbb E_s\sum_{e\ {\rm nn}} K(\cosh\nabla_e a-1)
 \le 2\pi K\lambda^2\log R + \pi K\lambda^4\cosh(\lambda)/12. \tag{3}
\]

## 长程代价对系统尺寸的一致估计

先用
\(\cosh(u-v)-1\le[(\cosh(2u)-1)+(\cosh(2v)-1)]/2\)
把两个峰分开。单峰中每条非零贡献的键，将距峰较近的端点记为 \(u\)，令
\(k=\max(1,d(u,s))\)，键长为 \(h=d(u,v)>1\)。此时 \(d(u,s)<R\)。由三角不等式和截断的单调性，
\(|\ell_R(u-s)-\ell_R(v-s)|\le\log(1+h/k)\)。
由于 \(2\lambda<1\)，单峰贡献满足

\[
 \cosh(2\lambda\,\nabla_e\ell_R)-1
 \le \cosh(\log(1+h/k))-1=\frac{h^2}{2k(k+h)}. \tag{4}
\]

固定 \(u\)，在 \(j\le h<j+1\) 内至多有 \(c(j+1)\) 个格点，\(c\) 与 \(L,u,s\) 无关。这可用互不重叠的单位方格夹在内外半径各放宽 \(\sqrt2/2\) 的圆环内证明。环面上选择最小镜像后，格点数由无限方格的同一上界控制。因此乘上 \(h^{-2-\sigma}\) 再求和，得到

\[
 \sum_{\substack{v:\,d(u,s)\le d(v,s)\\h>1}} h^{-2-\sigma}
       [\cosh(2\lambda\,\nabla_e\ell_R)-1]
 \le \frac{c'}{k}\sum_{j\ge1}\frac{j^{1-\sigma}}{k+j}
 \le c_\sigma k^{-\sigma}.
\]

最后一项由两段幂级数给出。\(j\le k\) 的贡献至多为 \(c'k^{-2}\sum_{j\le k} j^{1-\sigma}\)，\(j>k\) 的贡献至多为 \(c'k^{-1}\sum_{j> k}j^{-\sigma}\)。条件 \(1<\sigma<2\) 分别保证所需的两个积分界。对 \(u\) 再用一次圆环计数，得到 \(c''_\sigma(1+\sum_{j\le R}j^{1-\sigma})\le D R^{2-\sigma}\)。这个长程代价的上界对每个 \(s\) 都成立。

Lean 采用等价的二进壳层求和。若 \(k\in[2^m,2^{m+1})\)、\(h\in[2^n,2^{n+1})\)，两种位置计数分别至多为常数乘 \(4^m,4^n\)。设 \(v=2^{2-\sigma}\in(1,2)\)。对 \(n\le m\) 用式 (4) 的 \(h^2/(2k^2)\) 上界，计数后每个 \((m,n)\) 贡献至多为常数乘 \(v^n\)。对 \(n\ge m\) 用 \(h/(2k)\) 上界，相应贡献至多为常数乘 \(2^m(v/2)^n\)。两部分在 \(n=m\) 可重复计入。`dyadicTailBudget` 对任意远端截断验证总和至多为常数乘 \(v^{\lfloor\log_2 R\rfloor}\le R^{2-\sigma}\)。

## 先取热力学极限，再取弱耦合极限

式 (2) 对每个 \(s\) 成立，可对指数中的上界取平均，即对 \(\log|C|\) 的右端取平均。代入式 (3)、(4)，以及 \(2\lambda-2\pi K\lambda^2=\lambda\)，在上述距离条件下得到

\[
 |C_{g,L}(x)|\le A_0 R^{-\lambda}\exp(DgR^{1/8}). \tag{5}
\]

平移对称性给出 \(\langle|M_L|^2\rangle=L^{-2}\sum_x C_{g,L}(x)\)。对距离小于 \(4R+4\) 的格点用 \(|C|\le1\)，数目至多为 \((8R+9)^2\)。固定 \(R,g\) 并令 \(L\to\infty\)，这部分消失。因此 \(Q(g)\le A_0R^{-\lambda}\exp(DgR^{1/8})\) 对一切 \(R\ge1\) 都成立。在 \(g=0\) 令 \(R\to\infty\) 得 \(Q(0)=0\)。在 \(0<g\le1\) 取 \(R=g^{-8}\) 即得式 (1)，其中 \(A=A_0e^D\)。这个 \(R\) 是证明的试探半径，物理交越长度仍待确定。

要判定原短程准长程序是否保留，还需在同一温度取得足够慢的衰减，例如证明 \(C_{g,L}(x)\ge c(1+|x|)^{-\eta}\) 对 \(1\ll |x|\ll L\) 一致成立且 \(\eta<2\)，从而磁化率发散。长程模型本身就有一个可求和的平凡下界。把除被测键以外的所有耦合设为零，记该键的耦合为 \(j=g h^{-2-\sigma}\)。单键关联分子按 \(\phi\mapsto\phi+\pi\) 对称化后为 \(\int\cos\phi\,\sinh(j\cos\phi)\,d\phi/(2\pi)\ge j/2\)，归一化配分函数至多为 \(e^j\)。Ginibre 单调性因此给出 \(C_{g,L}(x)\ge j e^{-j}/2\)。这个空间幂次在二维可求和，所以仅靠观测到幂律尾部不足以识别准长程序。[Ginibre 不等式](https://doi.org/10.1007/BF01646537)

## 固定正耦合时，哪些自旋关联需要控制

直接优化式 (2) 的最右端会遇到一个严格限制。给每条无向边任选一个定向。若 \(f\) 是从 0 到 \(x\) 的单位流，则 \(\sum_e f_e\nabla_e a=a_0-a_x\)。由 \(\cosh u-1\ge u^2/2\) 和配方，

\[
 a_0-a_x-\sum_e J_e(\cosh\nabla_e a-1)
 \le \tfrac12\sum_e f_e^2/J_e. \tag{6}
\]

在边长 \(L=2^n\) 的环面上可以显式构造能量对 \(L\) 一致有界的流。以任一测量点 \(y\) 为角，取边长 \(s=2^j\) 的嵌套正方形 \(B_j\)。从 \(B_j\) 向 \(B_{j+1}\setminus B_j\) 的每一对格点送出 \(1/(4s^4)\)。该步将 \(B_j\) 上的均匀单位质量变为 \(B_{j+1}\) 上的均匀单位质量。该步的 \(3s^4\) 条边长均至多 \(2\sqrt2\,s\)，耦合均至少为 \(\min(K,g)(2\sqrt2\,s)^{-2-\sigma}\)。各步使用的边互不重叠，总能量至多为
\[
 \frac{3(2\sqrt2)^{2+\sigma}}{16\min(K,g)}
 \sum_{j=0}^{n-1}2^{j(\sigma-2)}.
\]
把两个测量点到全环面均匀分布的流相减，所得单位流能量至多为上述上界的四倍。由于 \(\sigma<2\)，固定 \(g>0\) 时式 (6) 的右端有一个与 \(L,x\) 无关的常数上界。这给式 (2) 的最后一个指数上界设定正的下限。该下限约束的是证明方法，不能作为物理关联的下界。

还可以核对式 (1) 中的幂次是否能靠改进试探场继续提高。在无限方格上，把式 (2) 的最右端对所有有限支集场取下确界，记为 \(U_g(x)\)。取 \(\delta=2-\sigma\)。格点拉普拉斯的傅里叶符号为
\[
 \kappa_g(q)=2K(2-\cos q_1-\cos q_2)+g\sum_{|z|>1}|z|^{-2-\sigma}(1-\cos(q\cdot z)).
\]
长程和在 \(q\to0\) 时夹在 \(c|q|^\sigma\) 和 \(C|q|^\sigma\) 之间。上界在 \(|z|=1/|q|\) 处分开，用 \(1-\cos t\le\min(2,t^2/2)\)。下界保留 \(1<|z|\le1/|q|\) 的项并用 \(1-\cos t\ge t^2/4\)。圆盘格点的反射和坐标交换对称性使加权 \((q\cdot z)^2\) 求和等于 \(|q|^2/2\) 乘上加权 \(|z|^2\) 求和。后者至少为常数乘 \(|q|^{-\delta}\)，可限制在最外层一个宽度成比例的圆环中验证。

记 \(G_g(x)\) 为 \(\kappa_g^{-1}\) 按 \((2\pi)^{-2}d^2q\) 归一化的傅里叶系数。用二次项从下方控制 \(\cosh u-1\)，傅里叶变换后逐个波数配方，得到 \(U_g(x)\ge\exp[-G_g(0)+G_g(x)]\)。固定 \(g>0\) 时 \(\kappa_g^{-1}\) 可积，故 \(G_g(x)\to0\)。在小波数区把最近邻符号换成 \(K|q|^2\)，对倒数的误差至多为 \(O(|q|^4)/(\mathrm{const}\,|q|^4)=O(1)\)，一致于 \(g\)。剩余径向积分夹在两个形如 \((2\pi)^{-1}\int_0^\epsilon r\,dr/(Kr^2+c g r^\sigma)\) 的量之间，故
\[
 G_g(0)=[2\pi K\delta]^{-1}\log(1/g)+O(1).
\]
前述紧支集双峰试探场在无限方格上同样适用。这给出 \(c_1g^{\,10/(3\pi)}\le\liminf_{|x|\to\infty}U_g(x)\le\limsup_{|x|\to\infty}U_g(x)\le c_2g^{\,10/(3\pi)}\)。两端界定的是对裸键权重做最优复平移所能得到的上界。实际自旋关联仍可能衰减得更快。

回到式 (2) 中间的配分函数。写 \(d_e=J_e(\cosh\nabla_e a-1)\)，并用 \(\langle\cdot\rangle_t\) 表示耦合为 \(J+td\) 的完整 XY 测度。有精确关系

\[
 \log\frac{Z(J+d)}{Z(J)}
 =\int_0^1\sum_e d_e\,\langle\cos\nabla_e\theta\rangle_t\,dt,\qquad
 \frac{d}{dt}\langle U\rangle_t=\operatorname{Cov}_t(U,W),\quad
 W=\sum_e d_e\cos\nabla_e\theta. \tag{7}
\]

式 (7) 给出了一个足以判相的具体目标。对某个 \(g_1>0\)，若式 (7) 中的长程键代价对 \(s\) 平均后，对所有允许的测量点和 \(R,L\) 都至多为 \(b\log R+O(1)\)，且 \(b<\lambda\)，式 (3) 留下的衰减指数至少为 \(\lambda-b>0\)。然后在式 (5) 的距离条件内取 \(R\) 与两点距离成正比。Ginibre 单调性把 \(g_1\) 的上界推广到 \(0\le g\le g_1\)。[Ginibre 不等式](https://doi.org/10.1007/BF01646537)

一个可严格检查的起点是把式 (7) 长程键代价中的显式因子 \(g\) 提出来，在 \(g=0\) 计算剩余系数。此时各插值测度只有最近邻键。在双峰试探场下 \(|\nabla_e a|\le\lambda\) 对所有最近邻键成立，故它们的强度至多为 \(K'=K\cosh\lambda<4/\pi\)。把式 (2)、(3) 的短程证明用于任意这样的非均匀耦合，以 \(1/(2\pi K')\) 为新的试探振幅，可得 \(|\langle\cos\nabla_e\theta\rangle_t|\le c(1+h)^{-\rho}\)，其中 \(\rho=1/(2\pi K')>1/8\)。对测量点距离小于常数的情形放大 \(c\) 即可。这个论证对原有试探场、\(t\) 和体积一致。

在式 (4) 后的求和中加入该因子，相当于把 \(\sigma\) 换成 \(\sigma+\rho>2\)。短边贡献成为 \(O(k^{-2})\)，远边贡献为 \(O(k^{-(\sigma+\rho)})\)，对 \(u\) 求和后得到 \(O(1+\log R)\)。这样控制的是显含 \(g\) 的长程项在零耦合处的系数。固定 \(g_1>0\) 后，插值测度自身也含有长程键。将对数代价估计延伸到那个点，是目前通往正阈值的缺口。

把这个缺口写成一个可检验的关联不等式。对给定试探场，令 \(c_e=\cosh\nabla_e a-1\)，
\[
 W_R=\sum_{e\ {\rm LR}} r_e^{-2-\sigma}c_e\cos\nabla_e\theta,\qquad
 V=\sum_{e\ {\rm LR}} r_e^{-2-\sigma}\cos\nabla_e\theta .
\]
在 \(u,t\) 插值测度中，最近邻耦合为 \(K(1+t c_e)\)，长程耦合为 \(u\,r_e^{-2-\sigma}(1+t c_e)\)。式 (7) 的长程代价是 \(g\int_0^1\langle W_R\rangle_{g,t}\,dt\)，而
\[
 \partial_u\langle W_R\rangle_{u,t}
     =\operatorname{Cov}_{u,t}(W_R,V+tW_R). \tag{8}
\]
若能找到与尺寸无关的 \(B<\infty\) 和 \(g_*>0\)，使
\[
 \mathbb E_s\int_0^1\operatorname{Cov}_{u,t}(W_R,V+tW_R)\,dt
 \le B(1+\log R)\qquad (0<u<g_*),
 \tag{9}
\]
则由已得的零耦合界 \(B_0(1+\log R)\)，长程代价至多为 \((gB_0+g^2B)(1+\log R)\)。取足够小但固定的 \(g>0\)，使 \(gB_0+g^2B<\lambda\)，就得到一直衰减到无限远的关联上界。式 (9) 是尚待证明的热关联估计。有限体积的恒等式 (8) 和从协方差上界传递到正耦合的均值定理都已在 Lean 中验证。

## 第二次复平移得到更强的弱耦合幂次

式 (9) 是控制固定正耦合下无限远关联的充分条件。在尚未控制四自旋协方差的情况下，可以直接估计式 (7) 中长键两端的二点关联。令 \(\delta=2-\sigma=1/8\)，记
\[
 \sigma'=\sigma-2\lambda,\quad \delta'=2-\sigma'=\delta+2\lambda,\quad
 \rho=\frac{1}{2\pi K\cosh\lambda},\quad \alpha=\frac{\rho}{\delta'} .
\]
在这里 \(1<\sigma'=1.6097417\ldots<2\)，\(\rho=0.1314711\ldots>\delta\)，\(\alpha=0.3368823\ldots\)。

固定外层试探场 \(a\)、平移 \(s\) 和插值参数 \(0\le t\le1\)。上文的距离比估计给出每个峰跨长度 \(h\) 的键时变化至多为 \(\log(1+h)\)。因此 \(|\nabla_e a|\le2\lambda\log(1+h)\)。用 \(\cosh b\le e^{|b|}\) 可得
\[
 J_e(1+t c_e)\le
 \begin{cases}
 K'=K\cosh\lambda,& h=1,\\
 2^{2\lambda}g\,h^{-2-\sigma'},& h>1 .
 \end{cases}
\]
最近邻上使用的是两峰支集分离后的较好估计。两个上界都与外层半径和体积无关。

现在只对这条被测长键的两端做另一次复平移，使用新的双峰、独立的单位格平移和振幅 \(\rho\)。式 (3) 至 (5) 只需要各键耦合的逐键上界，因此同样适用于此非均匀系统。在 \(h\ge16\) 时取内层半径 \(r=\min(h/16,g^{-1/\delta'})\)。由于环面最小镜像距离 \(h\le L/\sqrt2\)，有 \(r\ge1,\ h\ge4r+4,\ L\ge8r+8\)，且 \(g r^{\delta'}\le1\)。得到与 \(L,R,s,t,g,h\) 无关的有限常数 \(c\)，使
\[
 \left|\langle\cos\nabla_e\theta\rangle_{g,t}\right|
 \le c\big[(1+h)^{-\rho}+g^\alpha\big]. \tag{10}
\]
半径的选择给出 \(r^{-\rho}=\max((h/16)^{-\rho},g^\alpha)\)。在 \(h<16\) 时，增大 \(c\) 即由 \(|\cos|\le1\) 得到同一结论。

把式 (10) 代回式 (7)。按式 (4) 后的同一圆环计数，第一项把壳层指数改为 \(\sigma+\rho>2\)，每个较近端点的代价为 \(O(k^{-2})\)，对端点求和得到 \(O(1+\log R)\)。第二项与初次长键估计具有同一空间权重，并多出因子 \(g^\alpha\)。最近邻部分仍可用式 (3)。因此式 (5) 的右端可改进为
\[
 A_0 R^{-\lambda}
 \exp\!\left[B g(1+\log R)+D g^{1+\alpha}R^\delta\right].
\]
固定 \(R,g\) 先取热力学极限，再取 \(R=g^{-(1+\alpha)/\delta}\)。此时 \(g^{1+\alpha}R^\delta=1\)，且 \(g\log(1/g)\le1/e\)。故
\[
 Q(g)\le A g^p,\qquad
 p=\frac{\lambda}{\delta}\left(1+\frac{\rho}{\delta+2\lambda}\right)
 =1.4184762034\ldots . \tag{11}
\]
这里 \(A\) 可依赖固定的 \(K,\sigma\)。式 (10) 中的 \(g^\alpha\) 对固定 \(g>0\) 始终为正，因而这一推导仍允许无穷远关联存在平台。式 (9) 或同等强度的全尺度估计将区分两种相图。

该指数可以和使用原始耦合的谐波近似直接比较。在无限方格上把每一条余弦键改为相同耦合的二次势，取零均值高斯场。固定 \(g>0\) 时，前述 \(\kappa_g^{-1}\) 可积。角差的高斯特征函数给出 \(C_{\mathrm{harm}}(x)=\exp[-G_g(0)+G_g(x)]\)。由于 \(G_g(x)\to0\)，其长距离平台为 \(Q_{\mathrm{harm}}(g)=\exp[-G_g(0)]\asymp g^{10/(3\pi)}\)。这个平台也等于无限场中方窗平均自旋的热平均模平方在窗宽趋于无穷时的极限。两点上界与高斯平台的幂次不同，故完整余弦模型满足 \(Q(g)/Q_{\mathrm{harm}}(g)\to0\)。这里比较的是使用同一组裸耦合的两种模型。含有重整化刚度或涡旋的理论仍需单独检验。

## 在完整 XY 模型中测量长键

对原始均匀 Gibbs 测度，定义
\[
 B_R=\sum_{R\le |z|<2R}|z|^{-\sigma}C_{g,L}(z),\qquad
 D_R=R^{2-\sigma}\frac{B_R}{\sum_{R\le|z|<2R}|z|^{-\sigma}} .
\]
前者是长程核的热加权二阶空间矩在一个壳层的贡献，已提出 \(g\) 因子。后者校正了离散壳层的几何权重。它们诊断式 (7) 中远键的贡献。式 (7) 的充分条件还涉及非均匀插值测度。若 \(C(r)\) 的长距离主项为 \(r^{-\eta}\)，壳层预期按 \(R^{1/8-\eta}\) 变化。若存在磁化平台，足够远时它贡献 \(R^{1/8}\) 的增长。

每个 \((L,g)\) 使用 8 条独立链，有序与随机初态各 4 条。每条预热 10,000 次 Wolff 团簇翻转，再取 3,000 个样本，间隔 3 次翻转。表中是成对壳层差在独立链之间的均值和一个标准误。

| \(L\) | \(g\) | \(D_{16}-D_8\) | \(D_{32}-D_{16}\) |
|---:|---:|---:|---:|
| 64 | 0 | \(-0.01066\pm0.00022\) | — |
| 64 | 0.02 | \(-0.00515\pm0.00046\) | — |
| 128 | 0 | \(-0.02408\pm0.00039\) | \(-0.00950\pm0.00054\) |
| 128 | 0.02 | \(-0.01802\pm0.00026\) | \(-0.00396\pm0.00037\) |

原先 1,200 次翻转的预热在 \(L=128,g=0\) 留下明显初态偏差。延长预热、更换种子后，有序和随机初态在 \(R=8\) 的 \(D_8\) 均值由 0.6047、0.5762 变为 0.6066、0.6056。在 \(L=128,g=0.02\)，两组长预热 \(D_{16}\) 分别为 0.60969、0.60990。最长距离壳层受周期边界影响，同一壳层差随 \(L\) 的漂移大于统计误差。观察到的下降只描述这些尺寸。[正式模拟原始结果](xy_twist_shells_results.json) · [短预热对照](xy_twist_shells_short_warmup.json) · [模拟与傅里叶归一化复核](xy_twist_shells.py)

另起独立链直接测式 (8)。固定 \(g=0.02\)，两点相距 \(L/2\)，双峰平移取 \(s=(1/4,-1/4)\)。从均匀系统重加权到 \(t=0,1/2,1\)，使用精确权重
\(\exp[t\sum_e J_e c_e\cos\nabla_e\theta]\)。每个尺寸 8 条链，每条预热 10,000 次翻转后取 1,600 个样本，间隔 3 次翻转。对每个 \(R,t\) 的加权均值和协方差用独立链做删一 jackknife。长键可观测量的傅里叶实现与小格子上的逐键直接求和核对。下表是 \(L=128,t=1\) 的结果。

| \(R\) | \(\langle W_R\rangle\) | \(\operatorname{Cov}(W_R,V+W_R)\) | 协方差除以 \(1+\log R\) |
|---:|---:|---:|---:|
| 3 | \(0.11270\pm0.00024\) | \(0.08496\pm0.00634\) | \(0.0405\pm0.0030\) |
| 7 | \(0.33739\pm0.00046\) | \(0.28994\pm0.03154\) | \(0.0984\pm0.0107\) |
| 15 | \(0.61271\pm0.00060\) | \(0.62623\pm0.04211\) | \(0.1689\pm0.0114\) |

这些点的 \(\langle w\rangle^2/\langle w^2\rangle\) 均超过 0.9999，说明重加权本身造成的权重离散很小。归一化后的协方差仍在上升。式 (9) 要求任意大 \(R,L\)、一段正耦合以及对 \(s,t\) 的平均，在当前三种半径上尚无法区分趋于常数和缓慢发散。[非均匀测度的实现](xy_tilted_response.py) · [按独立链保存的加权统计量](xy_tilted_response_results.json)

## 复核范围

[XYResponse.lean](lean/XYResponse.lean) 从连续角度的乘积测度验证配分函数对数导数、协方差响应，以及从插值测度中每条键的关联上界推到配分函数之比。[XYContour.lean](lean/XYContour.lean) 从矩形轮廓积分逐个平移角变量，为有限图和实试探场验证式 (2) 的两步上界。[XYTwist.lean](lean/XYTwist.lean) 包含双峰分解、单键估计 (4)、含与不含热关联因子的二进壳层求和、单位流约束、两次截断半径的选择及 \(p>7/5\) 的严格比较。[XYMagnetization.lean](lean/XYMagnetization.lean) 定义最小镜像方格模型和磁化平方，核验近区计数、热力学极限及从改进的有限体积二点上界推出 \(Q(g)/g^{7/5}\to0\)。

各文件中的定理将假设写在 Lean 声明里。方格平移平均后的梯度积分、环面格点的逐壳计数和它们在非均匀测度中的组合，仍由纸笔从式 (2) 接到式 (5)、(10) 和改进后的有限体积界。无限方格上的傅里叶最优性推导也只在笔记中给出。式 (11) 尚未取得从微观模型开始的端到端 Lean 验证。

从 `lean` 目录运行 `.\.lake\toolchain\bin\lake.exe build`。从项目根目录用含 NumPy、Numba 的 Python 运行 `python xy_twist_shells.py --output xy_twist_shells_results.json` 和 `python xy_tilted_response.py --output xy_tilted_response_results.json` 可按记录种子复算。

Walther、Willsher 和 Knolle 从涡旋与自旋波的耦合出发，预言长程作用下仍可出现 BKT 转变。Giachetti 的重整化群分析把稳定的准长程序区间限制在 \(\sigma>7/4\)。Pan、Fan 和 Deng 的弱耦合模拟则支持 \(\sigma\le2\) 时短程准长程序失稳。式 (11) 仍容许所选参数下的两种磁化行为。[Walther 等的 PRL](https://doi.org/10.1103/9y2v-ybdb) · [Giachetti 的分析](https://arxiv.org/html/2610.10171v1) · [Pan 等的模拟](https://arxiv.org/html/2609.39267v2#S4.SS1)
