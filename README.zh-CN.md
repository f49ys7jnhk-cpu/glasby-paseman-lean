# 广义 Glasby–Paseman 序列的峰值

[English](README.md) · [整数幂证明](Lean/Conclusion.lean) · [实数幂证明](Lean/RealConclusion.lean) · [公理清单](Audit/)

同样取 $m=7$，四次幂的峰值在第 2 项，六次幂的峰值在第 3 项，项号从 0 开始。[整数差值](Lean/Gap.lean)说明了这次右移。把 $F_7(3)-F_7(2)$ 通分后，分子分别为 $-1\,733\,668$ 和 $1\,603\,554\,476$。

这里研究单位权重 $a=1$。对整数 $m\ge2$ 和 $0\le r\le m$，定义

$$
F_m(r)=\frac{\sum_{i=0}^{r}\binom{m}{i}^p}{\sum_{i=0}^{r}\binom{r}{i}^p},
\qquad L=\left\lfloor\frac{m+1}{3}\right\rfloor .
$$

两条定理都证明了序列严格上升至指定位置，随后严格下降，最大值唯一。

## 定理 1 · 整数幂

对所有整数 $4\le p\le100$ 和任意整数 $m\ge2$，峰值通常在 $L$。恰当 $m=6j+1$ 且 $1\le j\le K_p$ 时，峰值移至 $L+1$。

| $p$ | $K_p$ | 右移的行号 |
|---:|---:|:---|
| 4、5 | 0 | 无 |
| 6、7 | 1 | 7 |
| 8、9 | 2 | 7、13 |
| 10 | 3 | 7、13、19 |
| 20 | 8 | 7、13、…、49 |
| 100 | 68 | 7、13、…、409 |

[完整例外表](Lean/Large.lean)按 $p$ 索引，共有 3,064 组右移的 $(p,m)$。[峰位判定](Lean/Position.lean)把表中数值与右移条件连接起来。

## 定理 2 · 实数幂

对任意实数 $p\ge4$，令

$$
B(p)=\left\lceil\frac{p(p-1)}{4\left(1-\frac{3p}{2^p-1}\right)}\right\rceil.
$$

当 $L+1\ge B(p)$ 时，峰值在 $L$。这里包含等号，且 $p$ 没有上限。阈值以下的一般实数幂不在这条定理的结论内。

## 核验范围

[边界归约](Lean/Boundary.lean)把主比较移到 $m=3r+1$。[解析界](Lean/RealThreshold.lean)处理大指标区间。有限部分使用整数运算或[经 Lean 证明的区间界](Lean/Window.lean)。

两份公理清单都包含 `propext`、`Classical.choice`、`Quot.sound`，均无 `sorryAx`。

- [整数版](Audit/audit-Integer.txt)另有六项 `native_decide` 依赖，五项来自[分批证书](Lean/Certificates.lean)，一项来自[例外表方向核对](Lean/Table.lean)。这部分需要信任 Lean 的编译器和运行时。
- [实数版](Audit/audit-Real.txt)只有上述三项标准公理，无原生计算依赖。

## 复现

使用 Python 3.9 或以上、Lean 4.37.1 和 Mathlib v4.37.1。首次准备 Mathlib 时，请按[英文首页的命令](README.md#reproduce)下载对应缓存。随后从仓库根目录执行以下两条命令。可把 `../mathlib4` 换成已有 Mathlib 的路径。

```sh
python verify.py --mathlib ../mathlib4 --plan
python verify.py --mathlib ../mathlib4
```

第一条检查模块顺序和缓存。第二条编译并分别核对两条定理，将新报告写到 `build/`。可用 `--target integer` 或 `--target real` 单独检查。两个入口分别加载，以避开整数模块与拓扑库的同名声明 `residual`。

可选的 [Python 核验程序](scripts/verify_peaks.py)只使用标准库，执行 `python scripts/verify_peaks.py` 可独立检查有限部分。Lean 证明不读取 Python 的计算结果。
