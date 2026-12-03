# 与 Majda 猜想相关的一维双曲守恒律梯度估计反例

[English](README.md) · [论文 PDF](paper/paper.pdf) · [验证指南](VERIFICATION.md)

在本仓库中，数学家借助 BermudaScope 研究了与 Majda 猜想相关的一维双曲守恒律解的梯度估计问题，构造并证明了反例，对这一困扰学界近二十年的问题给出了否定答案，并附带 Lean 4 形式化验证。

## 🌟 什么是 BermudaScope？

BermudaScope（百慕大科研大模型系统）是面向真实科研全流程打造的 AI 科研系统，秉持 **“把探索交给人，把求证交给模型”** 的核心理念。

- 🧭 **以研究者为核心。** 由人的洞察与创造力引领研究问题与方向。
- 🌳 **透明推演与持续纠错。** 融合多智能体系统与自研专用模型，在可见的思维树上持续展开推导、验证与修正。
- 🔬 **跨学科科研支持。** 覆盖基础理论、计算科学与自然科学等领域的复杂科研任务。

## 📌 与 Majda 猜想相关的一维梯度估计反例

围绕 Andrew Majda 于 1984 年提出的完全线性退化系统全局光滑解猜想，2009 年的一篇论文在讨论该猜想时提出了相关的梯度估计问题：在某个固定的有限时间内，解的一致有界性是否足以控制其空间梯度？如果这条估计成立，就为证明全局正则性提供了一条路径。近二十年来，这一问题一直悬而未决。在本工作中，数学家借助 BermudaScope 构造并证明了一个反例：即使所有特征速度都是常数，解始终停留在同一个固定紧集内，其空间梯度仍可在有限时间趋于无穷。该结果表明，这条梯度估计无法对任意有界 `C¹` 初值成立。 [2009 年原文，第 4 节，式（4.14）–（4.15）](https://www.math.ualberta.ca/ijnam/Volume-6-2009/No-3-09/2009-03-11.pdf#page=8)

Majda 的原始表述要求初值具有一致局部 Sobolev 正则性。本文反例采用了一个不属于该正则性类的有界 `C¹` 初值。它对有界 `C¹` 情形下的梯度估计问题给出了否定答案，原始的 Sobolev 版本仍然开放。 [Majda（1984），第 89 页](https://link.springer.com/book/10.1007/978-1-4612-1116-7) · [论文第 3 节](paper/paper.pdf)

## 🔬 BermudaScope 做了什么

研究者明确了待检验的估计，并在探索过程中提供反馈。BermudaScope 搜索并构造了这个反例，完成了支撑论文主要结果的全部数学推导和证明。系统先构造了一个能够放大空间梯度的单波包，再对一系列波包进行缩放和空间拼接，得到一个固定的初值。系统证明，相应的解在整个演化过程中始终取值于同一个紧集，而空间梯度大小的上确界在时间趋近某个有限终点时趋于无穷，从而否定了一维线性退化双曲守恒律在有界 `C¹` 初值下的上述梯度估计。

## 🧩 在 Lean 中核验主要结果

使用 `import MajdaGradientBlowup` 加载定义和证明。

| 论文结果 | Lean 声明 |
| --- | --- |
| 定理 3.1 · 反例的存在性 | [`MajdaGradientBlowup.Proofs.printed_theorem31_from_citations`](MajdaGradientBlowup/Proofs/Quoted69Adapter.lean#L81) |
| 第 8 节 · 有界状态梯度估计对所构造数据不成立 | [`MajdaGradientBlowup.Proofs.gradient_estimate_false_from_citations`](MajdaGradientBlowup/Proofs/Quoted69Final.lean#L12) |

两条声明都将四项分析结果作为显式输入。[验证指南](VERIFICATION.md)列出了这些输入，并说明了各项检查所验证的内容。

## ⚡ 运行验证

安装 Git、Python 3.9 或更新版本，以及 [Elan](https://github.com/leanprover/elan)，然后在仓库根目录运行以下命令：

```sh
lake --version
lake exe cache get
python3 verify.py
```

**完整验证已在 Lean 4.32.0 上通过。** [验证记录](VERIFICATION.md#verification-record)

## 🌳 仓库结构

| 路径 | 内容 |
| --- | --- |
| [`paper/`](paper/) | 论文 PDF |
| [`MajdaGradientBlowup.lean`](MajdaGradientBlowup.lean) | Lean 库的公开入口 |
| [`MajdaGradientBlowup/`](MajdaGradientBlowup/) | 基础定义、反例构造，以及论文中有界 `C¹` 命题的形式化表述 |
| [`MajdaGradientBlowup/Proofs/`](MajdaGradientBlowup/Proofs/) | 波包估计、固定初值的组装，以及对应论文主要结果的证明 |
| [`checks/`](checks/) 和 [`verify.py`](verify.py) | 专项 Lean 检查和验证脚本 |
| [`lean-toolchain`](lean-toolchain)、[`lakefile.toml`](lakefile.toml) 和 [`lake-manifest.json`](lake-manifest.json) | Lean 和 Mathlib 的版本锁定及构建配置 |
| [`SHA256SUMS`](SHA256SUMS) | Lean 源码、验证脚本、构建配置和论文 PDF 的校验值 |

## 📄 许可证

本仓库的 Lean 源码、验证脚本和构建配置采用 [Apache-2.0](LICENSE) 许可。
