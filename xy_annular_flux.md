# 弱长程二维 XY 模型中穿过方框边界的净流

双端旋转给出了一个直接用自旋角重构磁化矢量的定理，文末给出中文表述。[问题示意图](prl_xy/figures/fig1_concept.pdf) · [定量结果图](prl_xy/figures/fig2_result.pdf) · [含图和完整推导的英文证明](prl_xy/derivation.pdf)

在边长 \(L\) 的周期方格上，取最近邻耦合 \(K=6/5\) 和长程耦合 \(g h^{-31/8}\)，\(h\) 为最小镜像欧氏距离。若相距 \(r\) 的两点之间的关联保持正值，几乎全部关联权重都须在**两个端点各自的邻域**内，靠一段指定键长范围传递接近全部的加权净流。这个范围的下限随 \(r\) 发散，上限可取约 \(r^{3/5}\)。两个邻域最终彼此分离。式 (49) 给出在固定正耦合下违反此条件的构型总权重，式 (50) 将同一键长范围写成原模型中可由自旋角测量的观测量。[此前的路径分解](xy_marked_paths.md) · [主图](figures/xy_flux/xy_flux.pdf)

## 源点、方框与归一化

取 \(x\ne y\)，记 \(r=d_\infty(x,y)\)，\(h_m^{\rm harm}=\sum_{j=1}^m 1/j\)。以下简写为 \(s_m=h_m^{\rm harm}\)，\(s_0=0\)。对每种长短键都使用已有的 XY 有向流表示。令 \(k_{uv}\) 是有向键 \(u\to v\) 的非负整数重数，\(q=\delta_x-\delta_y\) 是流出减流入的散度。每个有源构型的权重是 \(\prod_a (J_a/2)^{k_a}/k_a!\) 除以**零源**配分函数 \(Z_0\)。记此测度为 \(\mu_{xy}\)，其总质量恰等于 \(C_{xy}=\langle S_x\cdot S_y\rangle\le1\)。[流展开的原文](https://arxiv.org/pdf/2110.09465) · [从连续角度到正权重的 Lean 证明](lean/XYFourier.lean)

取方框 \(B_m=\{v:d_\infty(x,v)\le m\}\)，令
\[
 a(v)=s_r-s_{\min(d_\infty(x,v),r)}
       =\sum_{m=0}^{r-1}\frac{\mathbf1_{v\in B_m}}{m+1}.
\]
给每条无向键任选方向 \(e=(u,v)\)，记 \(j_e=k_{uv}-k_{vu}\)、\(\Delta_ea=a(u)-a(v)\)。键集 \(S\) 上的净流 \(W_S=\sum_{e\in S}j_e\Delta_ea\) 也等于各个方框的向外净流乘 \(1/(m+1)\) 后求和。方向选择不影响乘积。每个带源构型逐项满足
\[
 W_{\le b}+W_{>b}=s_r.\tag{39}
\]
下标指裸键欧氏长度是否超过 \(b\)。有向闭环可使单类键的净流为负，也可使其大于 \(s_r\)。

## 对指定键上的净流作指数估计

给每条无向键赋实数 \(d_e\)，并把正向和反向活度分别乘 \(e^{td_e}\)、\(e^{-td_e}\)。带源流的总权重由原模型的角积分给出，其中每条键在指数中的实部变成 \(J_e\cosh(td_e)\cos(\theta_u-\theta_v)\)。取绝对值并用 \(\cos(\theta_u-\theta_v)\le1\)，得到对所有有限环面和所有实数 \(t\) 成立的界
\[
 \int \exp\!\left(t\sum_e j_e d_e\right)d\mu_{xy}
 \le \exp\!\left(\sum_e J_e[\cosh(td_e)-1]\right).\tag{40}
\]
分母始终保留完整角积分。在 \(d_e=0\) 的键上无需支付代价。该步与复平移估计采用相同的角积分模长界，这里可以仅倾斜选定长度的键。[McBryan 与 Spencer](https://doi.org/10.1007/BF01609854)

先取 \(d_e=\Delta_ea\,\mathbf1_{h_e=1}\)。在 \(m<r\le\lfloor L/2\rfloor\) 时，穿过 \(B_m\) 的最近邻无向键至多有 \(8m+4\) 条，它们的场差绝对值为 \(1/(m+1)\)。方框四条边各有 \(2m+1\) 条向外的键，小环面上的重合只能减少条数。由双曲余弦的偶次级数，\(0\le z\le1\) 时 \(\cosh(tz)-1\le z^2(\cosh t-1)\)。因此 (40) 的指数至多为 \(8K s_r(\cosh t-1)\)。对 \(W_{\le1}\ge(1-\alpha)s_r\) 使用指数型 Markov 不等式，得到图 b 的单侧界
\[
 \mu_{xy}\{W_{>1}\le\alpha s_r\}\le e^{-s_r I_K(1-\alpha)},\qquad
 I_K(z)=z\,\operatorname{arsinh}\frac{z}{8K}
       -8K\left[\sqrt{1+(z/8K)^2}-1\right],\quad 0\le\alpha<1.\tag{41}
\]
这里取最优 \(t=\operatorname{arsinh}(z/(8K))\)。任意 \(z>0\) 都有 \(I_K(z)>0\)，所以这类构型的权重随距离至少按某个幂衰减。该式给出绝对贡献。如果要给出以带源流为条件的概率，还须除以实际的 \(C_{xy}\)。

## 键长截断可以随距离增长

现令 \(b\ge1\) 为整数，取 \(d_e=\Delta_ea\,\mathbf1_{h_e\le b}\)。由调和级数的增量递减，\(|d_e|\le s_b\)。设 \(E_1(a)=\sum_{\langle u,v\rangle}(a(u)-a(v))^2\)，上面的方框计数给出 \(E_1(a)\le8s_r\)。对任意最小镜像位移 \(z\) 选一条长为 \(|z|_1\) 的坐标路径。先用 Cauchy–Schwarz，再对起点平移求和，得到 \(\sum_u(a(u)-a(u+z))^2\le |z|_1^2 E_1(a)\)。对 \(L\ge3\) 用每条无向键的两个方向各取半权。因 \(|z|_1^2\le2|z|^2\) 以及 \(d_\infty=m\) 的壳有至多 \(8m\) 个不同的位移，
\[
 \sum_e J_e d_e^2\le 8s_r A_b,\qquad
 A_b=K+64g\,b^{1/8}. \tag{42}
\]
最后用了 \(\sum_{m=1}^{b} m^{-7/8}\le\int_0^b v^{-7/8}\,dv=8b^{1/8}\)。同一计算也可使用实际有限格的截断二阶矩，式 (42) 取的是对所有尺寸一致的简便常数。

给定 \(\epsilon>0\)，令 \(t_b=\min\{1/s_b,\epsilon/(16A_b)\}\)。因 \(|t_bd_e|\le1\)，可用 \(\cosh(t_bd_e)-1\le(t_bd_e)^2\) 控制 (40)。对正负两个方向分别求尾概率，并用 (39)，即有
\[
 \mu_{xy}\!\left\{\left|W_{>b}/s_r-1\right|\ge\epsilon\right\}
  \le 2\exp[-\epsilon t_b s_r/2].\tag{43}
\]
一侧事件可去掉前因子 2。只要 \(b(r)=o(s_r^8)\)，右端就趋零，因为 \(A_b/s_r\to0\)，且 \(s_b/s_r\to0\)。特别地，可取 \(b(r)=\lfloor s_r^4\rfloor\)。此时在固定 \(g>0\) 下存在常数 \(c=c(K,g,\epsilon)>0\)，使右端最终至多为 \(2\exp[-c\sqrt{\log r}]\)。该结论同时适用于只保留旧余项的正权重子集。

在 \(g=0.01,D=2\) 处，记 \(T_{xy}\) 为旧余项中还满足 \(|W_{>b(r)}/s_r-1|<\epsilon\) 的质量，\(T_{xx}=0\)。按此前的 \(H_L\) 方式对 \(T_{xy}\) 取端点平均，记作 \(T_L\)。由并集界，
\[
 0\le Q_L-T_L\le 50/L^2+
 \frac1{L^4}\sum_{x\ne y}\min\{1,2e^{-\epsilon t_{b(r)}s_r/2}\}
 \longrightarrow0.\tag{44}
\]
固定距离内的端点占所有端点对的比例趋零，余下端点的误差由 (43) 一致控制。式 (44) 从可能承载磁化的余项中，进一步去掉了由短键承担显著净流的构型。要证明固定正耦合处的磁化消失，仍需控制余下的构型。净流平衡约束所有占据键，也包括连接源与汇路径以外的闭环。

## 用自旋角直接测量

记 \(\phi=\theta_x-\theta_y\)，\(\phi_e=\theta_u-\theta_v\)。在流展开中将正、反有向键的重数各降低一次并取差，得到严格的有符号一阶矩恒等式
\[
 \int j_e\,d\mu_{xy}=J_e\langle\sin\phi\,\sin\phi_e\rangle.\tag{45}
\]
定义 \(P_{>b}=s_r^{-1}\sum_{h_e>b}J_e\Delta_ea\,\langle\sin\phi\,\sin\phi_e\rangle\)。它只需自旋角、格点位置和已知耦合。还有一个无需选择 \(\epsilon\) 的误差界
\[
 |C_{xy}-P_{>b}|\le\sqrt{8A_b/s_r}.\tag{46}
\]
证明中将角积分配分函数中的 \(\cos\phi_e\) 换成 \(\cos(\phi_e+v d_e)\)。闭流展开各项在 \(v=0\) 都具有最大实部，因此实配分函数在零处取最大值。对有限维光滑积分求二阶导，即有 \(\langle(\sum_e J_e d_e\sin\phi_e)^2\rangle\le\sum_e J_e d_e^2\langle\cos\phi_e\rangle\le\sum_e J_e d_e^2\)。用 Cauchy–Schwarz、(39)、(42) 和 (45) 即得 (46)。这里的自旋恒等式还有一个独立推导。在 \(\int\sin\phi\,\exp(\sum_e J_e\cos\phi_e)\,d\theta\) 中将每个角平移 \(v a(u)\)，积分值因角周期性保持不变。在零处求导，两项直接给出 \(s_r C_{xy}=\sum_e J_e\Delta_e a\langle\sin\phi\,\sin\phi_e\rangle\)。当 \(b=o(s_r^8)\) 时，远键自旋观测量与原二点函数的差随距离消失。

## 短最近邻段能够贡献多少磁化

记 \(Q_L=\langle|L^{-2}\sum_x S_x|^2\rangle\)。给定一个有源流，只要存在一条从 \(x\) 到 \(y\) 的有向简单路径，使每个极大最近邻段的两端相距至多 \(D\) 个最大坐标格距，就把这个流计入已控制部分。\(H_L\) 是其余有源流对 \(Q_L\) 的贡献。取 \(g=0.01,D=2,L\ge3\)。对相邻 \(x,y\)，在每个零源流上增加一条 \(a=x\to y\) 的弧，其活度为 \(\lambda=K/2\)。由反向删除的双射，含这条弧的有源流总质量恰为 \(\lambda\,\mathbb E_0[1/(1+k_a)]\)，且 \(\mathbb E_0 k_a=\lambda C_{xy}\le\lambda\)。整数 \(n\ge0\) 满足 \(n/(1+n)\le n/2\)，故直接路径贡献至少 \(\lambda(1-\lambda/2)=0.42\)。每点有四个不同最近邻，自关联精确贡献 1。上界采用之前证明的裸尾总和 \(S_\infty<73/30\) 和式 (35)。合起来有
\[
 \frac{67}{25L^2}\le Q_L-H_L\le\frac{6000}{167L^2}.\tag{47}
\]
## 两个端点附近分别可以截去极长的键

对任意 \(1\le R\le r\)，把构造 (39) 中的外半径 \(r\) 改为 \(R\)，仍有势降 \(s_R\)。记 \(a^x(v)=s_R-s_{\min(d_\infty(x,v),R)}\)，\(a^y(v)=-(s_R-s_{\min(d_\infty(y,v),R)})\)。二者都满足 \(a^\xi(x)-a^\xi(y)=s_R\)。给定整数 \(1\le b<B\)，令 \(W^\xi_{(b,B]}\) 是势场 \(a^\xi\) 上长度 \(b<h_e\le B\) 的键所承担的净流。只有接触 \(B_{R-1}(\xi)\) 的键才可能贡献，并且两个键端都在 \(B_{R+B}(\xi)\) 内。

令 \(\sigma=15/8\)，\(c_\sigma=(8/\sigma)(2\sqrt2)^\sigma\)。在 \(B\ge2\) 时，每个格点发出的长于 \(B\) 的耦合总和至多为 \(c_\sigma g B^{-\sigma}\)。事实上若 \(h>B\)，则最大坐标距离 \(m>B/\sqrt2\)，以 \(8m\) 界每壳位移数，并将 \(m^{-1-\sigma}\) 的尾和从 \(\lfloor B/\sqrt2\rfloor\) 作积分即可。对每个有向键，含此弧的有源流质量至多为 \(J_e/2\)，因为将这条弧减一次后，剩余固定电荷的傅里叶系数至多为 \(Z_0\)。把两种方向相加并取并集界，得到
\[
 \mu_{xy}\{\exists\text{ 占据键 }e,\ h_e>B,\ e\text{ 接触 } B_{R-1}(\xi)\}
 \le 4c_\sigma g R^2B^{-\sigma}. \tag{48}
\]
无论一条键属于源汇路径还是闭环，只要有端点在方框内，都参与这个估计。当事件不发生时，\(W^\xi_{(b,B]}=W^\xi_{>b}\)。对两个端点分别使用 (43) 并加上 (48)，有
\[
 \mu_{xy}\!\left\{\max_{\xi=x,y}\left|W^\xi_{(b,B]}/s_R-1\right|\ge\epsilon\right\}
 \le 4e^{-\epsilon t_b s_R/2}+8c_\sigma g R^2 B^{-\sigma} . \tag{49}
\]
取 \(R=\lfloor\sqrt r\rfloor,\ b=\lfloor s_R^2\rfloor,\ B=\lceil R^{6/5}\rceil\)。第一项最终至多为 \(4\exp[-c(\log r)^{3/4}]\)，其中 \(c>0\) 可依赖固定的 \(K,g,\epsilon\)。第二项为 \(O(g r^{-1/8})\)。此时 \(2(R+B)<r\) 最终成立，源与汇附近两组键空间上互不相交。在远距离关联有正下界的任何子列上，(49) 除以 \(C_{xy}\) 后给出**两个端点同时**满足上述净流条件的条件概率趋于一。两个端点之间的统计依赖完整保留在 \(\mu_{xy}\) 中。

对自旋角也能限制到同一键长区间。定义 \(P^\xi_{(b,B]}=s_R^{-1}\sum_{b<h_e\le B}J_e\Delta_e a^\xi\langle\sin\phi\,\sin\phi_e\rangle\)。注意 \(\sum_v |a^\xi(v)|=\sum_{m<R}|B_m(\xi)|/(m+1)\le 2R(R+1)\)。用 \(|\sin\phi\,\sin\phi_e|\le1\)、逐点耦合尾和以及 (46)，即得
\[
 |C_{xy}-P^\xi_{(b,B]}|
 \le \sqrt{8A_b/s_R}+\frac{2c_\sigma g R(R+1)}{s_R B^\sigma}
 \ \longrightarrow 0. \tag{50}
\]
例如可在 \(r\ge100\) 时取 \(\xi=x\)，在其余点对上把估计量设为零，再对所有有序点对取 \(L^{-4}\) 平均。该平均与 \(Q_L\) 的差趋零。证明只需把点距分成有限距离和尾部，(50) 的误差对 \(L\) 一致。长键贡献的测量只需端点邻域内的键，同时仍需测量 \(\theta_x-\theta_y\)。要判定磁化，剩下的是这个带符号自旋响应本身的体积平均是否趋零。

有限距离上可以用格点和改进 (50)。由于两倍电荷的傅里叶系数非负，\(\langle\sin^2\phi\rangle=(1-\langle\cos 2\phi\rangle)/2\le1/2\)。沿坐标的两个最近邻梯度能量又因方框对称而各为 \(E_1/2\)。故对给定位移 \(z\)，(42) 中的平移估计可改进为 \(|z|_1^2 E_1/2\)。设 \(U_R=8s_R-4\sum_{j=1}^R j^{-2}\)，它由逐壳使用 \(8m+4\) 给出 \(E_1\) 的上界。记
\[
 D_b=K+\frac g4\!\sum_{z\in\mathbb Z^2:\ 1<|z|\le b}
 |z|^{-31/8}|z|_1^2,\qquad
 |C_{xy}-P^\xi_{(b,B]}|
 \le\frac{\sqrt{D_b U_R/2}}{s_R}+
       \frac{2c_\sigma gR(R+1)}{s_R B^\sigma}. \tag{51}
\]
例如 \(r=10\,000\) 时，图 c 的区间是 \(26<h\le252\)。取 \(g=0.01\)，用 \(c_\sigma<192/5\) 并对 (51) 的有限和用整数幂作有理上包络，误差严格小于 \(0.97\)。这个数值说明在这一距离上允许的绝对误差仍然很大。若改问净流偏离一半的构型究竟有多少，(49) 在同处的右端约为 \(4.68\)，仍以总质量至多为一的界更紧。

## 主图与独立核对

[矢量 PDF](figures/xy_flux/xy_flux.pdf) · [可编辑 SVG](figures/xy_flux/xy_flux.svg) · [PNG 预览](figures/xy_flux/xy_flux.png) · [绘图代码](xy_flux_figure.py) · [作图数据](figures/xy_flux/source_data.csv)

**图 a** 给出 (47) 的严格上下界。色带涵盖有合格路径的流对磁化平方的贡献。两条边界的斜率均为 \(-2\)。

**图 b** 给出 (41) 在周期方格上的数值。横坐标为以格距为单位的点距，纵坐标为以 \(Z_0\) 归一化的有源流权重上界。所画两条线分别限制长程键承担的净流至多为零、至多为总量的一半。每个距离均取 \(L\ge2r\)。界衰减很慢，其绝对大小在图上保留。

**图 c** 给出 (49) 实际选用的键长区间。浅棕带的两侧是 \(b=\lfloor s_R^2\rfloor\) 和 \(B=\lceil R^{6/5}\rceil\)，虚线是端点间距 \(r\)。横轴只画满足两个端点的邻域不相交的距离。色带描述观测量的空间范围，(49) 和 (50) 给出对应的误差。

**图 d** 使用独立可解的自由链，链有 \(r\) 条最近邻键，两端再加一条 \(g r^{-31/8}\) 的长键。令长键向前的净占据为 \(j\in\mathbb Z\)。由散度守恒，链上每条键都携带 \(1-j\)，而 \(W_{>1}/s_r=j\)。写 \(b_j=I_{|j|}(K)/I_0(K)\)，\(u=g r^{-31/8}\)，图中每一项取自
\[
 w_j(r)=\frac{I_{|j|}(u)\,b_{1-j}^{\,r}}{\sum_{m\in\mathbb Z}I_{|m|}(u)b_m^{\,r}}.
\]
两个扇区 \(j\le0\) 和 \(j\ge1\) 的质量相加就是该有限图的两点关联。二者在 \(r=27\) 与 \(28\) 之间交换大小。由 \(0\le b_j\le1,\ b_1<1\) 以及 \(\sum_j I_{|j|}(u)=e^u\)，单列出 \(j=0\) 项就有 \(C_{\rm chain}(r)\le b_1^r+e^u-1\to0\)。这个算例显示，净流主要由远键承担也可能出现在没有磁化平台的系统。图 d 中的几何是一维链。

**英文图注**　Bounds on current transport in the long-range XY model at \(K=1.2\) and \(g=0.01\). **a**, Shading gives rigorous bounds on the contribution to the squared magnetization from currents admitting a path whose nearest-neighbour runs span at most two lattice spacings in the maximum norm. **b**, Upper bounds on the source weight carried by currents with the indicated long-bond flux across concentric squares. **c**, The shaded interval gives the bond lengths used near each endpoint in Eq. (49). The dashed line marks the separation. **d**, Exact current sectors for an open chain with one end-to-end bond. The sectors exchange dominance between 27 and 28 bonds. Lines join evaluations at integer separations.

## 核验范围与相态问题

Lean 从有限连续角 Gibbs 积分核验了全体带源整数流的指数矩 (40)、按端点势差的净流守恒、在给定梯度与能量界后的双侧尾界，以及指定弧集中出现任一占据弧的总权重界。定理 \(\mathtt{windowFluxTail}\) 还验证了从观测量去掉任意一组极长键后，增加的尾界代价至多为所去键的耦合和。机器验证包含全部占据重数的无穷级数及其可和性，项目整体构建和新模块的警告升错检查均通过。周期方格上 (41)–(42) 的壳层计数、(45)–(46) 的自旋响应证明、(47) 的双边系数与 (49)–(51) 的格点估计和极限在本文中以纸笔推导给出。[Lean 源码](lean/XYFlux.lean)

绘图脚本在 \(L=5,8,13,20\) 的周期方格上逐位移核对势场最大梯度、最近邻平方梯度和、截断二阶矩及裸耦合尾。对单条无向键计一次的 \(2\times2\) 周期方格，它用每角 23 点和 31 点的独立网格直接积分。取对角点为源、汇，得到 \(C=0.472477573\)，最近邻与其余键的自旋响应依次为 \(0.471301112\) 和 \(0.001176461\)，相加回到 \(C\)。图 d 将贝塞尔级数截在 \(|j|\le24\)，检查 \(|j|\le18\) 的结果一致，并在三格点用角积分另验。对图示 \(r\ge2\)，若 \(v=g\,2^{-31/8}/2\)，指标 \(|j|>24\) 的未归一化分子及分母尾部均以 \(2e^{v^2+v}v^{25}/25!<10^{-100}\) 为界。[复算脚本](xy_flux_figure.py) · [逐点数值](figures/xy_flux/source_data.csv)

数值研究在其所考察的长程 XY 模型中报告了 \(\sigma\le2\) 的铁磁有序相。近期的涡旋和自旋波理论则对 BKT 相能保持到何种范围给出了不同预测。本文对独立可调的弱长程耦合给出必要的净流条件，以及与平方磁化有相同热力学极限的观测量。固定 \(g=0.01\) 的磁化值和代数关联指数仍待确定。[2025 年蒙特卡洛研究](https://journals.aps.org/prb/abstract/10.1103/yghs-p5mg) · [2026 年 PRL 理论研究](https://journals.aps.org/prl/abstract/10.1103/9y2v-ybdb) · [2026 年 10 月涡旋屏蔽预印本](https://arxiv.org/abs/2610.10171)

## 从双端旋转到磁化矢量

令 \(z_x=e^{i\theta_x}\)，\(R=\lfloor\sqrt L\rfloor\)，\(H_R=\sum_{j=1}^R j^{-1}\)。在每个格点用同样的方框势 \(u_x(v)=(H_R-H_{\min(d_\infty(x,v),R)})/H_R\)。沿边 \(e=(s,t)\) 取 \(d_x(e)=u_x(s)-u_x(t)\) 和 \(\phi_e=\theta_s-\theta_t\)。只测量键长 \(\lfloor H_R^2\rfloor<h_e\le\lceil R^{6/5}\rceil\) 的扭矩 \(M_x=\sum_e J_e d_x(e)\sin\phi_e\)，由它构造横向自旋 \(z_x^{\rm w}=-i z_x M_x\)。测量所需的全部自旋都在距 \(x\) 至多 \(R+\lceil R^{6/5}\rceil=o(L)\) 的方框内。

记 \(m_L=L^{-2}\sum_x z_x\)，\(m_L^{\rm w}=L^{-2}\sum_x z_x^{\rm w}\)。对固定的非负有限耦合 \(K,g\)，当长程尾为 \(g h^{-31/8}\) 时，
\[
  \left\langle |m_L-m_L^{\rm w}|^2\right\rangle
     = O\!\left((\log L)^{-3/4}\right).
\]
因此沿任何尺寸子列，原磁化的均方根与这个可测量矢量的均方根之差趋于零。若原体系有自发磁化的平台，所选键长上的扭矩必能重现它。

证明的关键是对相距足够远的两个格点分别作局部旋转。令 \(F=\cos(\theta_x-\theta_y)\)、\(S=\sin(\theta_x-\theta_y)\)、\(X=A_x-M_x\)、\(Y=A_y-M_y\)，其中 \(A_\xi\) 对全部键求扭矩。对 \(C=\langle F\rangle\) 和 \(C_2=\langle S(M_x-M_y)-F M_xM_y\rangle\)，连续角积分给出
\[
 C-C_2=\left\langle F\left(XY-\sum_e J_e d_x(e)d_y(e)\cos\phi_e\right)\right\rangle
 =\operatorname{Re}\left\langle(z_x-z_x^{\rm w})\overline{(z_y-z_y^{\rm w})}\right\rangle .
\]
两个一次余项抵消，直接连接两处方框的键留下显式的混合导数项。先界住远点对的余项，再精确计数近点对，即可得到全系统的均方界。Lean 已核验有限图的旋转恒等式、给定二阶矩后的余项界，以及给定近远点对界后的求和步骤。格点能量估计和热力学极限见英文推导第 4–5 页。[Lean 源码](lean/XYWard.lean)

图 2 展示的是可证明的误差上界。取 \(K=1.2,\ g=0.01\)，在绘图网格上，双端修正的上界首次小于线性估计的上界发生在 \(r=2^{152}\)。这标定了这组常数能保证改进的尺度。固定弱尾下是否出现磁化平台，以及关联是否按幂律衰减，仍由相态问题决定。[逐点数值](prl_xy/figures/bounds.csv) · [制图脚本](prl_xy/figures.py)
