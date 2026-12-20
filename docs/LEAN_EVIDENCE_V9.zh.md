# 用 Lean 回执驱动下一步

2026-12-20 · DAS 前台实验 v9 · [运行代码](../proofloop/cycle.py) · [远端原始日志摘录](../evidence/lean_v9/remote.json) · [本轮清单与哈希](../evidence/lean_v9/4baf6bd3a8abdbe59f73368fcf7392fbd061f67fcb874c906b79355034889c5b/completed.json)

**决策为拒绝晋级。** 六道开发题上，保留经验节省了八次 Lean 调用。四道留出题上，学习策略只解出一题，直接调用同一个组合证明方法也能解出这一题，成本更低。查看错误之后又解决了三题。修复展示了如何利用反馈，尚无新样本证明它可以迁移。

## 三次远端实验

| 可核验的运行 | 触发变化 | 结果 |
| --- | --- | --- |
| [生成与复验](https://github.com/makai891124-prog/das-self-evolving-orchestrator/actions/runs/50610637791) | 固定六个 TIP 题面和 Lean 版本 | 从空记忆开始，保留经验与逐题重启各通过 6/6。故意错误的证明被拒绝 |
| [冻结后比较](https://github.com/makai891124-prog/das-self-evolving-orchestrator/actions/runs/50611177966) | 加入四个未用于拟合的题面 | 开发题上完成 18 次策略替换。留出题上三组均为 1/4。所有成败判定逐条复验 |
| [接入修复与停止条件](https://github.com/makai891124-prog/das-self-evolving-orchestrator/actions/runs/50611511126) | 加入本地模型的结构化假设和受限修复程序 | 自动拒绝晋级，错题复验 3/3。相同输入再次送入没有启动 Lean |

三次均由仓库分支推送触发。Linux 执行器在新的工作目录解题，使用固定摘要的 Lean 4.36.0。远端与 Windows 的两条事件链末端、修复触发摘要和 12 份证明文件的摘要一致，覆盖 10 个不同命题。分支上的工作流只有读取代码的权限，上传运行产物，不写回代码。三次运行重复了相同题目，不能当作三套独立盲测。机器人没有获得合并、账号管理或修改评测标准的权限。

## 成绩与计费口径

| 阶段 | 路线 | 通过 | 搜索阶段 Lean 调用 |
| --- | --- | ---: | ---: |
| 开发 | 保留最近一次同类成功路线 | 6/6 | 14 |
| 开发 | 每题清空历史 | 6/6 | 22 |
| 开发 | 对每道题实测三种曾成功的路线 | 用于拟合 | 18 |
| 留出 | 冻结的学习策略 | 1/4 | 18 |
| 留出 | 逐题重启 | 1/4 | 16 |
| 留出 | 直接运行组合路线一次 | 1/4 | 4 |
| 看过留出失败后 | 新的边界条件与交换律模板 | 3/3 | 3 |

搜索调用不含工具安装、负对照、复验、模型生成或人工开发。直接路线从开发阶段发现的方法中选定，每道题仅试一次，是较强的手工对照。三组均只解出列表拼接结合律。没有按总算力配平，不推断统计显著性。开发阶段的调用量下降约 36%，该数字不能外推到新题。

[开发轨迹](../evidence/lean_v9/4baf6bd3a8abdbe59f73368fcf7392fbd061f67fcb874c906b79355034889c5b/events.jsonl) · [冻结策略](../evidence/lean_v9/4baf6bd3a8abdbe59f73368fcf7392fbd061f67fcb874c906b79355034889c5b/challenge/policy.json) · [留出逐题结果](../evidence/lean_v9/4baf6bd3a8abdbe59f73368fcf7392fbd061f67fcb874c906b79355034889c5b/challenge/summary.json) · [诊断修复](../evidence/lean_v9/4baf6bd3a8abdbe59f73368fcf7392fbd061f67fcb874c906b79355034889c5b/repair/summary.json)

## 什么证据会改变动作

1. **历史发生冲突。** 同属带计数参数的题，原来的构造子提升在丢弃列表前缀时失效。系统撤销失效的优先级，保留原路线作为可再检验的候选。新目标与程序共同决定是否重复，单题最多尝试七个不同候选。
2. **编译通过仍可能失败。** 对首题使用简化会引入 `propext`。即使编译返回成功，系统仍要求 `#print axioms` 精确给出无公理依赖。通过后另启 Lean 复验。程序只允许生成器的受限语法。
3. **失败提供新的实验。** 早期框架只能解出 5/6。我看到筛选题的两次失败分别留在真假分支后，增加了按互补回执组合叶节点的规则。后续运行由程序生成组合并交给 Lean。训练后两个已见类型都选择同一组合路线，粗粒度类型没有识别循环嵌套或空列表的特殊情况。
4. **错误经验可以被独立推翻。** 使用 [项目公开的模型清单](https://huggingface.co/makai891124/HyperWorld-MultiSage-Council-v1.2/blob/138c1fbce232b63e37ea59413b88cc8b36647b92/council_manifest.json) 指定的 Qwen2.5-Coder-7B 本地量化模型，逐题读取三次失败。一个建议重述目标，一个误把去掉 n+1 个元素等同于去掉 n 个元素。系统在 n=y=0、列表为 [0] 时求出左侧 []、右侧 [0]，拒绝该建议。第三个建议给出去前缀操作的交换律。小样本未找到反例只允许进入证明环节。
5. **修复后不能回填原分。** 我补充了两个修复模板和可试的归纳骨架。程序从残留目标生成空列表边界引理，选择多次去前缀的合并方向，并在邻接交换图中搜索改写序列。模型只贡献候选，不执行模型文本。见 [边界证明](../evidence/lean_v9/4baf6bd3a8abdbe59f73368fcf7392fbd061f67fcb874c906b79355034889c5b/repair/tip90.lean)、[两层嵌套](../evidence/lean_v9/4baf6bd3a8abdbe59f73368fcf7392fbd061f67fcb874c906b79355034889c5b/repair/tip92.lean) 和 [三层嵌套](../evidence/lean_v9/4baf6bd3a8abdbe59f73368fcf7392fbd061f67fcb874c906b79355034889c5b/repair/tip93.lean)。
6. **无新证据就停止。** 内容摘要绑定输入、代码和提案，同一个存档重复执行时核对文件清单后返回。运行中断则保留现场，防止部分结果混入已完成样本。当前工作流每次推送使用新目录，跨运行去重需要复用同一存档。哈希用于发现漂移，无法替代独立签名或可信执行环境。超时只用于中止失控进程。

## 数据独立性与开放题边界

题源为 [TIP 仓库固定版本](https://github.com/tip-org/benchmarks/tree/bace5b2f0e45d526ec82ce5de6b25fe024984161/benchmarks)，包括 IsaPlanner 和 Productive Use of Failure in Inductive Proof 两个集合。保留了上游 [BSD 许可](../proofloop/TIP-LICENSE)，本项目新增代码按仓库 [MIT 许可](../LICENSE) 开放。前六题用于开发。固定翻译器后选取本次归档中剩余可解析的四题，已查看操作类型和参数结构，未用四题的成败拟合冻结策略。它们都是列表归纳问题。无法排除预训练见题，也没有独立机构监考。

[翻译器](../proofloop/tasks.py) 解析受支持的全称等式，绑定声明和源文件摘要。列表函数在 [Lean 前置定义](../proofloop/Prelude.lean) 中手工对应。Lean 验证翻译后的命题，未形式化证明两种语言的语义完全一致。每道题的 `PROVED` 只针对这一 Lean 声明。

另一路真实访问了 [Goldbach](https://www.goldbach.tech/) 的十个研究台。两次都读到 64 条开放题摘要。修改后可对信息不全的摘要限额补查，实际补查 10 份，5 份返回可读取的开放详情，均无参与人数。另 5 份未确认，不能推断它们已经关闭。未认领或提交平台题。见 [脱敏汇总](../evidence/lean_v9/scout.json)。参与人数门槛是本地调度策略。未向上游发送问题、解答或拉取请求。

## 可复现入口

在项目根目录使用 Python 3.10 或以上和可运行的 Lean 4.36.0，工具链标识见 [lean-toolchain](../proofloop/lean-toolchain)。下列命令的第一行在新目录运行，第二行验证同样的输入不再消耗证明器预算。

```sh
python -B proofloop/cycle.py results/reproduction_v9
python -B proofloop/cycle.py results/reproduction_v9
python -B -m unittest discover -s tests -p test_evidence_v9.py -v
```

在完整 DAS 工作区，运行 `python -B -m orchestrator.lean_evidence_v9` 会将开发、冻结和修复三个阶段的卡片写入本机问题账本。有新增记录才会刷新能力队列，积分权重为零。该入口不启动轮询服务。远端使用[结构化模型提案](../proofloop/proposals.json)，复现不需要模型权重。完整本机另有可选的 [提案导出程序](../proofloop/propose.py)，依赖本地模型资产和 DAS 硬件租约。未发布模型权重、平台原始详情、访问凭证或私有工作区历史。

## 从自省走向自驱

[Reflexion](https://arxiv.org/abs/2303.11366) 将反馈保存在后续决策可用的记忆中。[Huang 等人的实验](https://arxiv.org/abs/2310.01798) 提醒我们，缺乏外部反馈时自我修正可能损害推理表现。[自动课程学习](https://arxiv.org/abs/1704.03003) 探索了用学习进展选择下一个样本。这里将反馈落实为可重放的编译结果、可推翻的等式和带成本的对照实验。事件入口采用 [GitHub 推送触发](https://docs.github.com/en/actions/reference/workflows-and-actions/events-that-trigger-workflows#push)。

下一项值得检验的机制是让候选策略先预测自己在哪些未见结构上会失败，再用单位验证成本下的新增解题数选择下一个实验。优先选择方法之间存在分歧且有独立判定器的题。若只有重复报错或同一题的改写，暂停并保留缺口。若未来新题上的胜率和成本确实优于两个对照，才进入人工复核。当前代码实现了否决、有限修复与停止，尚未实现自主扩充题库、无人工介入发明新语法或更新模型权重。
