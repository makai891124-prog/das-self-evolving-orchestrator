# 十阶原题的两种完整编码和一种放松

对照[指定边界](border48.md)。原题要求 A、B、C 均为十阶拉丁方，三对正交。以下试验都允许三张同时变化。[运行记录](array48.json)里没有满足全部条件的解。超时对存在性没有判定力。

## 不固定任何一张

[五元组精确覆盖](whole48.py)用五列 r、c、A、B、C，要求任意两列的 100 种符号对各出现一次。这同时保证格子完整、拉丁条件和三组正交。首行首列已固定 19 个五元组。删去与之冲突的候选，剩余 21,249 个布尔变量和 810 项覆盖要求。Z3 4.13.4 在 300 秒内返回 unknown。

[第二种编码](channel48.py)直接对三个方阵的每格赋值。为每一对方阵增设一个表，记录有序符号对所在的行。格子的两个符号蕴含表项。若符号对重复，表项唯一迫使两格同行，拉丁条件又迫使它们同列。因此 100 个符号对恰各一次。反过来，任何真解都给出这种表。固定一个符号，在每行恰出现一格，另一个符号遍历全部十种，所以索引表本身也是拉丁方。共 6,000 个变量、112,860 条子句。三个求解器各给 240 秒，均中断，记录为 null。

在独立 Python 环境复跑。时间、冲突数和停止点会因机器而异。

```sh
python -m pip install z3-solver==4.13.4.0 python-sat==1.9.dev27
python -B -c "from horizon10.whole48 import search; print(search(300000))"
python -B -m horizon10.channel48 glucose42 240
python -B -m horizon10.channel48 minisat22 240
python -B -m horizon10.channel48 maplechrono 240
```

## 交换行、列和方阵后再留一张自由

把 [Wanless 的近解](https://users.monash.edu.au/~iwanless/data/MOLS/neartripleMOLS10.txt)写成五列。任选彼此正交的四列，指定其中两列为新行列，另两列为固定输出，按题设允许重排、重命名，再任意补最后一张。这个范围比指定某一份 B、C 更宽。[四列枚举](four48.py)的结论是**至多 286，未证明能达到**。其他来源的四列基底依然开放。

原始列按 r、c、U、V、W 排列，可保留的集合只有 rcUV 和 rcUW。枚举有序行列与三种输出角色。对每一原点，固定输出在首列至首行的符号匹配记为 f、g，目标首列为 u、v。共同行列顺序 h、z 满足 f h = z u 和 g h = z v。故需枚举 (f⁻¹ g) h = h (u⁻¹ v) 的全部共轭，再由第一式定 z。目标相对置换的环长为 1、2、2、5。两条二环可互换，各环可旋转，唯一不动点确定原点。共 47,520 份对齐。按每种坐标次序下自由符号必须连接的首行首列格对去重，得 1,980 份。

对自由方阵的每个符号，枚举经过指定格对、代价不超过 3 的匹配线。代价是两张固定方阵沿线的重复数之和。若无则取下界 4。对最低代价线有 1 到 24 条的符号，搜索其中最多能同时选取几条不交的线。无法同时取到最低代价的每个符号必须至少再缺 1 对。暂时忽略其他冲突只会放松下界。加强后的缺数下界最小为 14，出现 18 次。用与 [border48](border48.md) 相同、已核摘要的文本执行 `python -B -m horizon10.four48 INPUT`。

## 能否通过暂时破坏拉丁条件脱困

保留首行首列和五列各符号的总出现次数。最小化十个投影的缺数之和，零缺数才可还原为解。按 rc、rA、rB、rC、cA、cB、cC、AB、AC、BC 排列。不同于只对合法拉丁方计算的 300 分覆盖，缺数小的中间态可以违反拉丁条件。

[交换搜索](Array48.cs)在之前的 269 构造和这里的 276 构造共尝试 1,620 万步，最好缺 23。随后[成块重排](Blocks48.cs)从 277 出发，任取一列的两个值，允许在相应的二十行内保持计数地重新分配。其余四列不动。每个次级符号若分到两边，该投影就多一对。用这个目标对局部赋值搜索，允许平移和暂时变坏。五条轨迹各三千万步，最好均缺 19，得到三份不同的状态，投影缺数只有两种形状。

```text
0 3 0 0 2 0 0 10 4 0
0 5 0 0 2 0 0  7 5 0
```

[独立复核](spread48.py)逐一遍历三份状态各 225 个两值块，枚举保持总数和边界的分配，三份都没有严格下降的一步。这个停滞只排除了单步严格改进。尚可尝试跨两列协作、一次调整三个值或沿等价平台移动。三份状态均有行列缺陷，不能当作 281 分拉丁构造。

复跑局部试验可在仓库根目录使用 PowerShell 7，输出写入独立临时目录。将最后一个参数改为 30000000 并使用种子 43 至 47 可运行五条长轨迹。最后一条 Python 命令直接核对已公开的记录。

```powershell
$dir = (New-Item -ItemType Directory -Path (Join-Path ([IO.Path]::GetTempPath()) ([guid]::NewGuid()))).FullName
$w = (Get-Content -Raw horizon10/border48.json | ConvertFrom-Json).witnesses
$csv276 = Join-Path $dir 'a.csv'
$csv277 = Join-Path $dir 'b.csv'
[IO.File]::WriteAllText($csv276, (($w.'276' -join '').ToCharArray() -join ','))
[IO.File]::WriteAllText($csv277, (($w.'277' -join '').ToCharArray() -join ','))
Add-Type -Path (Resolve-Path horizon10/Array48.cs) -CompilerOptions '/optimize'
Add-Type -Path (Resolve-Path horizon10/Blocks48.cs) -CompilerOptions '/optimize'
[Array48]::Run(3,$csv276,$dir,2)
[Blocks48]::Run($csv277,$dir,43,50000)
python -B -m horizon10.spread48
```
