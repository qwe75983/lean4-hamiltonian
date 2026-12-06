# 投稿准备与 0 元发布路线清单（lean4-hamiltonian）

> 所有文件均已准备完毕，仅需把 `paper/main.tex` 与 `LICENSE` 中的 `[Your Name]`、`[your-email@example.com]`、`[0000-0000-0000-0000]` 替换成你的真实署名信息即可。

## 推荐 0 元三步走投稿路线（由易到难、层层叠加含金量）

### 第 1 步：GitHub 开源 + Zenodo 一键归档拿永久 DOI（0 元、立刻生效）
1. 在 GitHub 新建公开仓库 `lean4-hamiltonian`，把本目录全部推送上去。
2. 用 GitHub 账号登录 https://zenodo.org → 开启该仓库同步 → 在 GitHub 发布一个 `v1.0.0` Release。
3. Zenodo 会自动生成一个**全球永久可引用的学术 DOI**（`10.5281/zenodo.xxxxxxx`），简历和论文里都能直接写！

### 第 2 步：arXiv 学术预印本（0 元、Google Scholar 自动收录）
1. 目标分类：**`cs.LO`（Logic in Computer Science）**，交叉分类 **`math.CO`（Combinatorics）**。
2. 先在 https://orcid.org 免费注册一个 ORCID（只需姓名+邮箱），填进 `paper/main.tex`。
3. 打包 `paper/main.tex` 和 `paper/references.bib`（以及编译生成的 `.bbl` 或在 Overleaf 免费在线编译检查 PDF 版面）。
4. 注册 https://arxiv.org 上传源码包；如果是首次投稿且没有 `.edu` 邮箱，系统会给你一个 Endorsement 链接，拿着第 1 步的 GitHub + Zenodo 链接去 Lean Zulip（https://leanprover.zulipchat.com）或发邮件给形式化领域学者请求一次背书即可。

### 第 3 步：正式同行评审期刊（0 元钻石开源，最对口！）
- **首选免费正规期刊**：***Journal of Formalized Reasoning* (JFR)**（https://jfr.unibo.it）
  - 专门接收形式化证明方法与精巧代码架构论文，**审稿与发表全程 0 元（Diamond Open Access）**，不需要交任何版面费或会议注册费！
- **备选会议（若后续继续加码）**：若之后我们再补上「可计算闭包算法 + Chvátal–Erdős 定理 / Mathlib4 对接」，还可以投 **ITP / CPP Proof Pearl**。

## 投稿前 3 项自检
- [ ] 已替换 `paper/main.tex` 和 `LICENSE` 中的姓名 / 邮箱 / ORCID 占位符；
- [ ] 在 Overleaf（https://www.overleaf.com 免费）导入 `paper/main.tex` + `paper/references.bib`，检查 PDF 排版无溢出；
- [ ] 本机再次运行 `lake build` 与 `lake env lean VerifyAxioms.lean` 确认 0 警告、0 `sorry`。
