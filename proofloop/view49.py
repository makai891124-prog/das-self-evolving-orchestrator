"""Standalone paired replay. Filters never merge repetitions into new tasks."""

from .recall44 import archived as archived
from . import retest49 as r, confirm49 as c
from pathlib import Path
import json, sys

f = r.f
b = r.b


def records():
    test = r.policies()
    out = []
    for round_i, loc in enumerate((f.Q, r.h.HOME, c.t.ROOT)):
        for t in f.TAGS:
            for batch in (0, 1):
                for k, records in b.read(loc / f"{t}{batch}.json").items():
                    for item in records:
                        for ix, arm in enumerate(f.ARMS):
                            z = item[arm]
                            _, _, _, group, case, _ = z["id"]
                            y = z["scores"]
                            for w in range(1 if round_i == 2 else 2):
                                if round_i == 2:
                                    j = z["actual"][0]
                                    ev = dict(
                                        index=j,
                                        zero=1,
                                        one=0,
                                        reverse=1 - j,
                                        possible=z["moves"][0] != z["moves"][1],
                                        effective=y[0] != y[1],
                                        bit=1 - j,
                                    )
                                    ready = bool(j)
                                    alt = z["actual"][3]
                                    undo = dict(
                                        index=z["actual"][2], effective=ev["effective"]
                                    )
                                elif round_i:
                                    code = test["open" if w else "active"]
                                    p, ev, alt, ready = r.reconstruct(z, code)
                                    undo = r.reconstruct(z, [0] + code[1:])[1]
                                    name = "预约"
                                else:
                                    code = b.policy()
                                    p = (
                                        code["models"]["project"]
                                        if w
                                        else b.label(code, z["x"])
                                    )
                                    ev = f.trial(z, p)
                                    undo = f.trial(z, b.ablate(p, 0))
                                    ready = p != code["fixed"]
                                    alt = 0
                                    name = "准备"
                                a = y[ev["index"]]
                                contrasts = [
                                    f.diff(a, y[ev[u]])
                                    for u in ["zero", "one", "reverse"]
                                ]
                                contrasts.extend(
                                    [
                                        f.diff(a, y[alt]),
                                        f.diff(a, y[undo["index"]]),
                                        f.diff(a, y[0]),
                                    ]
                                )
                                contrasts.extend(f.diff(a, x) for x in z["reference"])
                                out.append(
                                    [
                                        2 * round_i + w,
                                        ix,
                                        int(k[-1]),
                                        batch,
                                        t,
                                        int(k[2]),
                                        group,
                                        case,
                                        int(ready),
                                        int(ev["possible"]),
                                        int(ev["effective"]),
                                        int(undo["effective"]),
                                        ev["bit"],
                                        *contrasts,
                                    ]
                                )
    assert len(out) == 20736
    return out


PAGE = """<!doctype html><html lang="zh-CN"><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>一次观测的机会 · v49</title>
<style>
*{box-sizing:border-box}body{font:15px/1.65 system-ui,"Microsoft YaHei",sans-serif;background:#f4f4ee;color:#172d31;margin:0}main{width:min(1110px,96%);margin:24px auto 60px}
header{display:flex;gap:18px;align-items:center;justify-content:space-between;flex-wrap:wrap}h1,h2,p{margin:5px 0}h1{font-size:clamp(24px,4vw,36px);letter-spacing:-1px}h2{font-size:18px}
small,.hint{color:#4c6366;font-size:13px}.brand{color:#076958;font-weight:700;letter-spacing:2px}
.box{background:#fff;border-radius:14px;border:1px solid #dce4de;padding:18px;margin:12px 0}select,button{border:1px solid #bbccc5;border-radius:8px;background:white;font:inherit;padding:6px 8px;color:#153c36;cursor:pointer}button:hover{background:#d3eee6}button:disabled{opacity:.5}label{font-size:13px;color:#4d6967}select{display:block;font-size:14px;max-width:100%}
.row,.fields{display:flex;align-items:end;gap:12px;flex-wrap:wrap}.grid{display:grid;grid-template-columns:1.05fr 1fr;gap:15px}.grid>.box{margin:0}b,strong{font-variant-numeric:tabular-nums}.stats{display:grid;grid-template-columns:repeat(5,1fr);gap:8px;margin:12px 0}.stats div{padding:12px 16px;background:#153c3b;border-radius:12px;color:#cde6df}.stats strong{display:block;font-size:28px;color:white}table{border-collapse:collapse;width:100%;font-size:14px;text-align:right;margin:7px 0}td,th{border-bottom:1px solid #edf0ed;padding:6px 1px}th:first-child,td:first-child{text-align:left}th{font-weight:500;color:#5a6a69}.up{color:#006551}.down{color:#aa4129}
.bar{height:13px;display:flex;border-radius:6px;overflow:hidden;background:#eef1ee}.bar i{background:#167962}.bar i:last-child{background:#ba583d}.barrow{display:grid;grid-template-columns:100px 1fr 46px;align-items:center;margin:8px 0;gap:10px}
#note,#story{padding:10px;background:#eff4f0;border-radius:9px;margin:10px 0}input{accent-color:#076958;width:min(320px,80%)}.tag{font-size:12px;padding:4px 9px;border:1px solid #bed2c9;border-radius:12px}
@media(max-width:780px){.grid{grid-template-columns:1fr}.stats{grid-template-columns:repeat(3,1fr)}.stats div{font-size:12px;padding:8px}.stats strong{font-size:22px}.box{padding:12px}.fields label{max-width:100%}}
</style><main><header><div><div class="brand">DAS　/　实验 49</div><h1>未来有机会用上这次观测吗？</h1></div><span class="tag">本地回放 · 每条路径 54 次查询</span></header>
<div class="box fields"><label>实验与干预<select id="phase"><option>首测 · 自主准备</option><option>首测 · 总是准备</option><option>确认 · 自动预约</option><option>确认 · 改变起步</option><option>复测 · 重新生成</option></select></label>
<label>前端<select id="arm"><option>完整</option><option>撤 v37</option><option>进一步撤路由</option></select></label><label>编码<select id="flip"><option>原编码</option><option>镜像</option></select></label><label>批次<select id="batch"><option>两批合计</option><option>第一批</option><option>第二批</option></select></label><label>题族<select id="domain"></select></label><button id="reset">重置</button></div>
<div class="stats" id="stats"></div>
<div class="grid"><div class="box"><h2>实际选择和对照逐题相比</h2><div class="hint">胜负按最终最好成绩计算。平局保留在分母中。</div><table><thead><tr><th>对照</th><th>胜</th><th>负</th><th>平</th><th>净胜</th></tr></thead><tbody id="table"></tbody></table></div>
<div class="box"><h2>改变行动规则后，机会怎样变化？</h2><p class="hint">同一个反馈规则下，两种末步选择带来不同成绩才算有效。首测与确认还原第 52 步，复测对比仅保留生成能力的规则。</p><div id="flow"></div><div id="note"></div>
<h2>逐条看反例</h2><div class="row"><select id="pick"><option>判据选错</option><option>判据选对</option><option>新创造机会</option><option>失去机会</option></select><button id="prev">上一条</button><button id="next">下一条</button></div><div id="story"></div></div></div>
<div class="box"><h2>十阶拉丁方 · 行动预算改变最佳查询</h2><p class="hint">选定中心的一项隐藏行序试验。共有 362,880 种行序。一次查询或一次尝试各计一单位，条形长度按本例最大覆盖 520 缩放。</p>
<label>查询后可尝试 <b id="amount"></b> 次　<input type="range" id="attempt" min="0" max="12" value="8"></label><div id="chart"></div><b id="best"></b></div>
<p class="hint">同一目标的两种起点、镜像、工具变体和干预不是独立样本。BBOB 无镜像。此页完全离线。预留实验不足三个不同点时回退全读，不归功于反馈。</p></main>
<script>
const data=RECORDS,curve=CURVE,el=id=>document.getElementById(id),sel=id=>el(id).selectedIndex;
let page=0,examples=[];
function fill(){
const tags=[...new Set(data.filter(r=>r[2]===sel('flip')).map(r=>r[4]))].sort();
el('domain').innerHTML='<option>全部题族</option><option>去掉最大流与星偏差</option>'+tags.map(t=>'<option>'+t+'</option>').join('');
}
function show(){
const r=examples[page];
el('story').innerHTML=!r?'当前筛选下没有这样的记录。':(page+1)+' / '+examples.length+'　<b>'+r[4]+'</b>　批 '+(r[3]+1)+'，起点 '+(r[5]+1)+'，组 '+r[6]+'，目标 '+r[7]+'<br>判据值 '+r[12]+'　对反向反馈 '+['负','平','胜'][1+r[15]]+'　对全读 '+['负','平','胜'][1+r[18]];
el('prev').disabled=page===0; el('next').disabled=page+1>=examples.length;
}
const bar=(name,n,max)=>'<div class="barrow"><span>'+name+'</span><div class="bar"><i style="width:'+n*100/Math.max(max,1)+'%"></i><i></i></div><b>'+n+'</b></div>';
function render(){
const phase=sel('phase'),arm=sel('arm'),flip=sel('flip'),batch=sel('batch'),d=sel('domain'),domain=el('domain').value;
const rows=data.filter(r=>r[0]===phase&&r[1]===arm&&r[2]===flip&&(!batch||r[3]===batch-1)&&(!d||(d===1?!['maxflow','star'].includes(r[4]):r[4]===domain)));
const count=fn=>rows.filter(fn).length,n=rows.length;
const nums=[n,count(r=>r[8]),count(r=>r[9]),count(r=>r[10]),count(r=>r[15]>0)];
el('stats').innerHTML=['配对记录',phase===4?'选择隔离排序':phase>=2?'成功预约':'启动准备','末步实点不同','末步成绩不同','判据选对'].map((t,i)=>'<div>'+t+'<strong>'+nums[i]+'</strong></div>').join('');
el('table').innerHTML=['固定反馈 0','固定反馈 1','反向反馈','撤探测直接买两点','还原准备','全读','固定 v48','动态单特征','局部扰动','重启'].map((t,i)=>{
if(i===3&&phase<2)return '';if(phase===4&&i===3)t='预留重训';if(phase===4&&i===4)t='仅生成重训'; const w=count(r=>r[13+i]>0),l=count(r=>r[13+i]<0);return '<tr><td>'+t+'</td><td>'+w+'</td><td>'+l+'</td><td>'+(n-w-l)+'</td><td class="'+(w>=l?'up':'down')+'">'+(w-l)+'</td></tr>'}).join('');
const cs=[count(r=>r[10]&&!r[11]),count(r=>!r[10]&&r[11]),count(r=>r[10]&&r[11])];
el('flow').innerHTML=cs.map((k,i)=>bar(['新创造','丢失','保留'][i],k,Math.max(...cs))).join('')+'<small>两边都没有有效机会的记录共 '+(n-cs.reduce((a,b)=>a+b,0))+' 条。</small>';
el('note').textContent=phase===4?'末轮两种候选都重新生成。分支编号由早期信息决定。仅生成重训选到同一规则，因此上图两边的可用机会相同。':phase===2?'主方案第 52 步选择全读。切到“确认 · 改变起步”检查另一种准备动作。':phase===3?'先选择与全读距离最远的点。还原时用相同的预约顺序重新取点。':'固定反馈只控制末步的选择，底层候选仍可能看见探测成绩。';
examples=rows.filter([r=>r[15]<0,r=>r[15]>0,r=>r[10]&&!r[11],r=>!r[10]&&r[11]][sel('pick')]);page=0;show()
}
function plot(){
const k=Number(el('attempt').value),vs=[curve[k+1][0],curve[k][1],curve[k][2]],labels=['多试一次','先查第 1 行','先查第 5 行']; el('amount').textContent=k;
el('chart').innerHTML=labels.map((name,i)=>bar(name,vs[i],520)).join('');
el('best').textContent='同成本覆盖最多的方案为 '+labels.filter((_,i)=>vs[i]===Math.max(...vs)).join('、')+'。';
}
document.querySelectorAll('select').forEach(x=>x.onchange=()=>{if(x.id==='flip')fill();render()});
el('reset').onclick=()=>{document.querySelectorAll('select').forEach(x=>x.selectedIndex=0);el('attempt').value=8;fill();render();plot()};
el('prev').onclick=()=>{page--;show()};el('next').onclick=()=>{page++;show()};el('attempt').oninput=plot;
fill();render();plot();
</script></html>"""

if __name__ == "__main__":
    curve = b.read(f.ROOT.parent / "horizon10/value49.json")["summary"]["examples"][
        "reversal"
    ]["curve"]
    Path(sys.argv[1]).write_text(
        PAGE.replace("RECORDS", json.dumps(records(), separators=(",", ":"))).replace(
            "CURVE", json.dumps(curve)
        ),
        encoding="utf8",
    )
