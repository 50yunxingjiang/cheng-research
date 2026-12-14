# 复核有数 · Review Bounds

这是一份本机试用包。需要 Python 3.10 或更高版本，脚本仅使用标准库。程序只读指定的输入，只有指定新文件时才写出名单或结果。抽样、核分和区间计算不访问网络，不读取聊天记录，不发送消息。和模型交流时，仍要遵守所用产品的数据处理约定。敏感的原表可以只交给本地脚本，给模型看汇总数字即可。

## 不安装也能试

把压缩包完整解开，在含有本页的目录打开终端。Windows 也可将下列命令的 `python` 换成能启动 Python 3.10 或以上版本的命令。

```text
python -I -B plugins/review-bounds/skills/review-bounds/scripts/review.py plan --n 100 --budget 50 --faults 5 --target 0.95
```

这个例子假定 100 条记录中至少有 5 条有错，能完整查完其中的 50 条。为保证最坏情况下至少有 95% 的机会抽到一项错误，可以预先指定 10 项，再从余下 90 项均匀抽 40 项。抽到不等于认出来。错误数量的下限由使用者提供，程序不知道实际有几项出错。

```text
python -I -B plugins/review-bounds/skills/review-bounds/scripts/review.py compare --input plugins/review-bounds/skills/review-bounds/references/example.csv --exceptions 0
```

四条练习记录中，左减右的最终分差仍可能是 −2 到 1，所以不能宣告胜者。加上核对结果后再看。

```text
python -I -B plugins/review-bounds/skills/review-bounds/scripts/review.py compare --input plugins/review-bounds/skills/review-bounds/references/example.csv --exceptions 0 --checks plugins/review-bounds/skills/review-bounds/references/checked.csv
```

在接受了前述参考答案与零例外条件的前提下，左边确定领先一分。核对结果来自示例文件，使用真实数据时只填已经确认的分差。

## 装进本机的 Codex

这里只说明如何在自己的机器上选择安装。若只想用命令核算，做到上一节就够了。完整解压本地版，保留隐藏目录，进入包含这份说明和 `.agents` 的文件夹。以下命令在 Codex CLI 0.177.4 验证。只把认识、已读过的插件加入自己的环境。

```text
codex plugin marketplace add .
codex plugin list --available --marketplace review-bounds-local --json
codex plugin add review-bounds@review-bounds-local --json
codex plugin list --marketplace review-bounds-local --json
```

在能访问该插件的新会话中，试着说「用复核有数算一算，100 条里至少 5 条有错，我有 50 个名额，想有 95% 把握抽到一条有错的，能指定多少条？」需要结果显示出条件、数字和名额分配。卸载时在终端执行以下命令。

```text
codex plugin remove review-bounds@review-bounds-local
codex plugin marketplace remove review-bounds-local
```

## 把自己的数字带进来

- [抽查计划](plugins/review-bounds/skills/review-bounds/references/sampling.md)给出优先检查和随机检查名额的算法。识别率只给一个数字时，先看错项是否可能一起漏。选中一条错误记录和真正发现它是两件事。
- [配对核对](plugins/review-bounds/skills/review-bounds/references/paired.md)列出 UTF-8 表格、复核答案和一次性统计抽样的格式。两套预测必须固定，使用同一标准，逐条等权计 0 或 1 分。拿不准旧标签是否可信时，只给 `id,left,right` 三列，保留较宽的范围。不能把缺的预测填成弃答。
- 想抽名单先定总体、抽多少、愿意承担多大风险，抽中哪几条就核哪几条。只核容易的，或多抽几次挑一个满意的，都会破坏按方案算出的概率。真正的标签由复核者提供。
- 指定自己选定的本地普通文件。别把隐私资料贴到模型对话里。输出名单、样本和复核表留在本机，自己保管。使用网络盘或同步目录时，操作系统可能同步文件。
- 这是可独立运行的研究工具。数字核对和隔离试装只覆盖所述条件。小型模型实操中两边均答对了 16 道题，尚无证据表明使用插件的人更准确。

## English quick start

Review Bounds is a local calculator for allocating a fixed review budget and bounding the score difference between two frozen sets of binary predictions. It cannot determine truth or infer how many faults exist. Python 3.10+ is required. Use the first three examples above without installing anything, or add this local marketplace to Codex CLI. Run from this directory. Keep the hidden folders. The first example permits 10 priority slots and needs 40 random slots under the stated assumptions. The next two show an unresolved interval [−2, 1] and a final margin of +1 after review.

Read the linked references before using new data. Use only your own selected, local files. Do not paste sensitive content into a chat. The calculator has no network client or external dependencies. A model, the host and connected storage may have separate data policies. For removal use the two commands under the installation instructions. This is a local trial, with no public listing. Equal performance on a brief model exercise does not establish an accuracy benefit.
