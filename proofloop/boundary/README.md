# 什么时候值得切换求解器

同样的十二次观察之后，给当前程序、近邻工具、旧势场和修正势场各补六次查询，比较最终最优结果。三批共 1,152 条路径。旧的分配程序只为一半路径保留后六次机会。补齐之前遗漏的路径后，上一轮第二批的比较方向发生反转。用获准继续的路径评价所有路径会产生选择偏差。

**结论**　新程序能从已付费历史中提取一定的分配信号，仍未证明动态调用外部工具优于本地替代方案。第二次训练选择固定使用修正势场，在独立确认集上平均优于近邻和旧势场，但略逊于第一版撤工具程序。没有晋级基础模型或修改生产配置。

## 实验顺序与自主演化范围

1. 核对上一轮全部轨迹摘要。按相同种子重建每条路径，复查原有预算和切换分支，再补全未获查询机会的分支。[旧回执摘要](ledger.json) 中每批 384 条，有 192 条没有暴露在切换操作下。[补全账本](restored.json) 按原预算分组。第二批获准继续的子组里近邻领先 0.167 个百分点，未获准继续的子组里本地方法领先 0.342 个百分点。合并后本地方法领先 0.087 个百分点。
2. 从 [Hugging Face 项目](https://huggingface.co/makai891124/HyperWorld-MultiSage-Council-v1.2/blob/138c1fbce232b63e37ea59413b88cc8b36647b92/council_manifest.json) 复用本地 Qwen2.5-Coder-7B-Instruct Q4_K_M，核对权重 SHA-256 为 `509287f78cb4d4cf6b3843734733b914b2c158e43e22a7f4bf5e963800894d3c`。保留 [30 个初始程序](proposals.json)、[16 个补救提案](corrections.json)、[8 个复审提案](rates.json) 的请求摘要、输出和时间。模型文本经过受限解释器，未作为 Python 模块导入。检查器只衡量局部性质，无法直接证明决策收益。
3. 模型提出标签错配、时间趋势和留一空间预测误差等实验。十个原始权重函数均未通过。程序搜索尝试去掉列表过滤条件和加入常量，保留第六号程序的修复版。损失按已付费范围缩放至 0 到 100，权重为 101 减损失。用距离衰减计算吸引力，再加不同强度的远探项。field0、field4、field10 的远探系数分别为 0、0.4、1。旧势场采用不同权重和远探系数，二者的差异不能全部归因于单一算子。
4. 开发阶段依次使用 4、8、11、14 个旧表。给每种动作拟合相同前缀上的相对收益，逐表留出，比较不同深度、不同收益截断和固定方法。验证不优于原方法时保留原程序。前 3 轮的可调用工具版均未切换。第 4 轮按真实标签和错配标签的留一近邻预测误差差值，在近邻、低远探和高远探之间选择。撤工具版只用本地分支的实测结果重新训练。预算决策单独拟合，避免把工具收益算成分配收益。[全部策略](trained.json)
5. 第一份 [冻结清单](lock.json) 在访问新表前保存。两批各 384 条。看过这两批后，它们成为第二阶段开发材料。复审程序搜索组合本地模型给出的领域胜负差和有符号总增益，两项都支持才接受专门化。重新逐域留出后，系统撤回了条件路由和不均等分配，保留 field4。[重新筛选记录](second.json) 和 [第二份冻结清单](second_lock.json) 在访问第三批前保存。只有第三批能用于新规则的独立确认。本地清单没有外部可信时间戳。

人为给定的部分包括可观察输入、预算、候选方法、终局损失、反例性质、程序变异方式、树学习框架与复审安排。模型和搜索程序负责具体表达式、修复、划分、参数选择和经验筛选。模型无法完全自主定义任务价值。

## 相同前缀与费用

所有策略都先获得同一条自主搜索生成的 12 点历史，下一步从 8 个候选中挑选。隔离进程禁用 site 和外部包，不获得全表目标或工具结果。先锁定同一方向内所有路由，再由评测器另算后续分支。这里付费指目标函数的查询次数，未计入硬件、训练和墙钟时间。影子分支确实消耗计算资源，单个受评策略只承担自己路径的预算。

| 18 次查询后的平均损失，越低越好 | R 数据 | UCI | 第三批 PMLB |
|---|---:|---:|---:|
| 继续原自主程序 | 3.392 | 24.375 | 12.047 |
| 后六步直接使用近邻 | 3.423 | 24.444 | 12.171 |
| 后六步直接用旧势场 | 3.582 | 24.308 | 12.932 |
| 第一版允许动态切换 | 3.244 | 24.454 | 12.022 |
| 第一版撤工具重训 | 3.117 | 24.338 | 11.772 |
| 固定修正势场 field4 | 3.072 | 24.309 | 11.808 |

分数为最优已查值距离全表最优值的差除以目标极差，表中使用百分比。程序账本乘 100,000 取整，1,000 单位是 1 个百分点。重复种子、同表和反向任务不是独立领域。全部结论限于该搜索游戏。

- 保留同域、同方向、相同动作频数，比较每条路径被随机分配给其他路径动作的期望值。第一版动态路由相对该对照分别改善 0.104、0.008、0.251 个百分点。分母 31 对应其余 31 条历史。这种对照也对齐了工具调用量。费用比较的[零导入 Lean 引理](Matched.lean)仅验证算术。
- 另做事后归因。在实际被送往近邻的 218、181、195 条路径上，将近邻结果与同前缀撤工具版本比较，近邻平均分别落后 0.180、0.204、0.158 个百分点。两种路由的非工具分支也可能不同，因此不能把整套策略差额都归给近邻。
- 预算实验每对任务合计 30 次，同一自主求解器选 12 加 18 或各 15 次。动态规则相对均分三批分别退步 0.253、0.224、0.159 个百分点。不要把这一组与 18 次固定查询组直接比较。
- 第三批回执 effects 中 on-on 比较复审后的工具可用策略与初版相应策略。off-off 同理。两种复审策略都选 field4。它比直接近邻平均改善 0.363 个百分点，但六个表中有三个退步。相对旧势场平均改善 1.124 个百分点，五个表改善，一个退步。按逐域不退步的标准未通过。

## 来源与复现

第一批使用 [Rdatasets 固定版本](https://github.com/vincentarelbundock/Rdatasets/tree/1dcc2bf5f955cc1224a3e1307256e1fe86b68dae/csv) 的 DAAG 和 MASS 数据。[第二批](large.json) 使用 UCI 的 [Seoul](https://archive.ics.uci.edu/dataset/560/seoul+bike+sharing+demand)、[Metro](https://archive.ics.uci.edu/dataset/492/metro+interstate+traffic+volume)、[Superconductivty](https://archive.ics.uci.edu/dataset/464/superconductivty+data)、[Online News](https://archive.ics.uci.edu/dataset/332/online+news+popularity)、[Beijing PM2.5](https://archive.ics.uci.edu/dataset/381/beijing+pm2+5+data) 和 [Air Quality](https://archive.ics.uci.edu/dataset/360/air+quality)。[确认集](confirmation.json) 使用 [PMLB 固定版本](https://github.com/EpistasisLab/pmlb/tree/7c1f4bdc00136dc2e55c87fa6b8ba6e8af6d1a68/datasets) 的六张新表。来源独立，测试协议自行设计，未经这些机构认证。没有再分发原始数据或权重。

完整命令见 [CI](../../.github/workflows/boundary-v17.yml)。在仓库根目录的 Python 3.12 环境中可按下面顺序重放，无需 GPU。第一次下载需要联网。要用本地生成器再实验，可给 repair 和 transfer_rate 命令各传入独立的新目录，生成回执不会替换已有材料。

```sh
python -m pip install networkx==3.4.2 numpy==2.2.6 scipy==1.15.3 scikit-learn==1.7.2 openpyxl==3.1.5 xlrd==2.0.2
python -B -m unittest discover -s tests -p 'test_boundary.py' -v
python -B -m proofloop.observe.trial r cache/past
python -B -m proofloop.observe.trial p cache/past
python -B -m proofloop.boundary.ledger cache/past
python -B -m proofloop.boundary.recover cache/past r cache/bank
python -B -m proofloop.boundary.recover cache/past p cache/bank
python -B -m proofloop.boundary.archive cache/past cache/bank
python -B -m proofloop.boundary.learn cache/bank
python -B -m proofloop.boundary.experiment small cache/unseen
python -B -m proofloop.boundary.experiment large cache/unseen
python -B -m proofloop.reconsider cache/unseen
python -B -m proofloop.boundary_confirmation cache/unseen
lean +leanprover/lean4:v4.36.0 proofloop/boundary/Matched.lean
```
