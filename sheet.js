const flat=a=>a.flat(Infinity);
const nums=a=>flat(a).filter(x=>typeof x==="number"&&Number.isFinite(x));
const sum=a=>a.reduce((x,y)=>x+y,0), mean=a=>sum(a)/a.length;
const variance=(a,s=false)=>sum(a.map(x=>(x-mean(a))**2))/(a.length-(s?1:0));
const sort=a=>[...a].sort((x,y)=>x-y);
function percentile(a,p){a=sort(a);if(p<0||p>1||!a.length)throw Error("#NUM!");let i=p*(a.length-1),l=Math.floor(i);return a[l]+(i-l)*((a[l+1]??a[l])-a[l])}
function prank(a,x){a=sort(a);if(x<a[0]||x>a.at(-1)||a.length<2)throw Error("#N/A");let i=a.indexOf(x);if(i<0){i=a.findIndex(y=>y>x)-1;i+=(x-a[i])/(a[i+1]-a[i])}return Math.floor(i/(a.length-1)*1000+1e-8)/1000}
function pairs(x,y){let X=flat(x),Y=flat(y);if(X.length!==Y.length)throw Error("#N/A");let p=X.map((v,i)=>[v,Y[i]]).filter(([a,b])=>typeof a==='number'&&typeof b==='number');if(p.length<2)throw Error("#DIV/0!");return [p.map(v=>v[0]),p.map(v=>v[1])]}
function reg(x,y){let [X,Y]=pairs(x,y),mx=mean(X),my=mean(Y),xx=sum(X.map(v=>(v-mx)**2)),yy=sum(Y.map(v=>(v-my)**2)),xy=sum(X.map((v,i)=>(v-mx)*(Y[i]-my))); if(!xx)throw Error("#DIV/0!");let b=xy/xx;return {b,a:my-b*mx,r:yy?xy/Math.sqrt(xx*yy):NaN}}
const FX={
SUM:(...a)=>sum(nums(a)),COUNT:(...a)=>nums(a).length,COUNTA:(...a)=>flat(a).filter(x=>x!==null&&x!=="").length,
AVERAGE:(...a)=>mean(nums(a)),MEDIAN:(...a)=>percentile(nums(a),.5),
"MODE.SNGL":(...a)=>{let A=nums(a), counts={};A.forEach(x=>counts[x]=(counts[x]||0)+1);let max=Math.max(...Object.values(counts));if(max<2)throw Error("#N/A");return A.find(x=>counts[x]===max)},
MIN:(...a)=>Math.min(...nums(a)),MAX:(...a)=>Math.max(...nums(a)),
"VAR.P":(...a)=>variance(nums(a)),"VAR.S":(...a)=>variance(nums(a),true),"STDEV.P":(...a)=>Math.sqrt(variance(nums(a))),"STDEV.S":(...a)=>Math.sqrt(variance(nums(a),true)),
"QUARTILE.INC":(a,q)=>percentile(nums([a]),q/4),"PERCENTILE.INC":(a,p)=>percentile(nums([a]),p),"PERCENTRANK.INC":(a,x)=>prank(nums([a]),x),
STANDARDIZE:(x,m,s)=>{if(s<=0)throw Error("#NUM!");return (x-m)/s},
CORREL:(x,y)=>reg(x,y).r,PEARSON:(x,y)=>reg(x,y).r,SLOPE:(y,x)=>reg(x,y).b,INTERCEPT:(y,x)=>reg(x,y).a,RSQ:(y,x)=>reg(x,y).r**2,"FORECAST.LINEAR":(v,y,x)=>{let r=reg(x,y);return r.a+r.b*v},
"COUNTIF":(a,c)=>flat([a]).filter(v=>{let m=String(c).match(/^(<=|>=|<>|<|>|=)?(.*)$/),op=m[1]||"=",b=m[2],av=v,bv=b;if(b!==""&&Number.isFinite(Number(b))){bv=Number(b);av=Number(v)}return op==="="?(typeof bv==="string"?String(av).toLowerCase()===bv.toLowerCase():av===bv):op==="<> " ? av!==bv:op==="<>"?av!==bv:op==="<"?av<bv:op===">"?av>bv:op==="<="?av<=bv:av>=bv}).length,
ROUND:(x,d=0)=>Math.round(x*10**d)/10**d,ABS:Math.abs,SQRT:Math.sqrt,POWER:Math.pow,"SUMPRODUCT":(a,b)=>{let [x,y]=pairs(a,b);return sum(x.map((v,i)=>v*y[i]))}
};
function colName(i){let s="";for(i++;i>0;i=Math.floor((i-1)/26))s=String.fromCharCode(65+(i-1)%26)+s;return s}
function pos(ref){let m=ref.replaceAll("$","").match(/^([A-Z]+)(\d+)$/i);if(!m)throw Error("#REF!");let c=0;for(let l of m[1].toUpperCase())c=c*26+l.charCodeAt(0)-64;return [Number(m[2])-1,c-1]}
function refAt(r,c){return colName(c)+(r+1)}
function sheetCalc(cells,ref,seen=new Set()){ref=ref.replaceAll("$","").toUpperCase();if(seen.has(ref))throw Error("#CIRC!");let raw=cells[ref]??"";if(raw==="")return null;if(typeof raw==="number")return raw;if(!String(raw).startsWith("=")){let n=Number(raw);return Number.isFinite(n)&&String(raw).trim()!==""?n:String(raw)}let nseen=new Set(seen).add(ref);return parseFormula(String(raw).slice(1),cells,nseen)}
function parseFormula(s,cells,seen=new Set()){
let tokens=[],re=/\s*("(?:[^"]|"")*"|\$?[A-Z]+\$?\d+|(?:\d+(?:\.\d*)?|\.\d+)(?:E[+-]?\d+)?|[A-Z_][A-Z0-9_.]*|[+\-*/^(),:%;])/iy,p=0;while(p<s.length){re.lastIndex=p;let m=re.exec(s);if(!m){if(!s.slice(p).trim())break;throw Error("#NAME?")}tokens.push(m[1]);p=re.lastIndex}let i=0,peek=()=>tokens[i],take=()=>tokens[i++];const scalar=x=>Array.isArray(x)?x[0]:x??0;
function expr(){let x=term();while(["+","-"].includes(peek())){let o=take(),y=term();x=o==="+"?Number(scalar(x))+Number(scalar(y)):scalar(x)-scalar(y)}return x}
function term(){let x=power();while(["*","/"].includes(peek())){let o=take(),y=power();if(o==="/"&&!scalar(y))throw Error("#DIV/0!");x=o==="*"?scalar(x)*scalar(y):scalar(x)/scalar(y)}return x}
function power(){let x=unary();if(peek()==="^"){take();x=scalar(x)**scalar(power())}return x}
function unary(){if(peek()==="-"||peek()==="+"){let o=take();return (o==="-"?-1:1)*scalar(unary())}let x=atom();while(peek()==="%"){take();x=scalar(x)/100}return x}
function atom(){let t=take();if(!t)throw Error("#VALUE!");if(t==="("){let x=expr();if(take()!==")")throw Error("#VALUE!");return x}if(t.startsWith('"'))return t.slice(1,-1).replaceAll('""','"');if(/^\$?[A-Z]+\$?\d+$/i.test(t)){if(peek()===":"){take();let [r,c]=pos(t),[r2,c2]=pos(take()),a=[];if(Math.abs(r2-r)*Math.abs(c2-c)>100000||r2>10000||c2>1000)throw Error("#REF!");for(let j=Math.min(r,r2);j<=Math.max(r,r2);j++)for(let k=Math.min(c,c2);k<=Math.max(c,c2);k++)a.push(sheetCalc(cells,refAt(j,k),seen));return a}return sheetCalc(cells,t,seen)}
if(/^[\d.]/.test(t))return Number(t);let f=FX[t.toUpperCase()];if(!f||take()!=="(")throw Error("#NAME?");let a=[];if(peek()!==")"){a.push(expr());while([",",";"].includes(peek())){take();a.push(expr())}}if(take()!==")")throw Error("#VALUE!");return f(...a)}
let value=expr();if(i!==tokens.length)throw Error("#VALUE!");if(typeof value==="number"&&!Number.isFinite(value))throw Error("#DIV/0!");return value}
function displayValue(cells,r){try{let v=sheetCalc(cells,r);return v===null?"":typeof v==="number"?String(Number(v.toPrecision(9))):String(v)}catch(e){return e.message.startsWith("#")?e.message:"#VALUE!"}}
function shiftFormula(s,dr,dc){if(!String(s).startsWith("="))return s;return String(s).replace(/"(?:[^"]|"")*"|\$?[A-Z]+\$?\d+/gi,t=>{if(t.startsWith('"'))return t;let m=t.match(/^(\$?)([A-Z]+)(\$?)(\d+)$/i),[r,c]=pos(t);r+=m[3]?0:dr;c+=m[1]?0:dc;return r<0||c<0?"#REF!":m[1]+colName(c)+m[3]+(r+1)})}
function csvParse(s){let rows=[],row=[],v="",q=false;for(let i=0;i<s.length;i++){let c=s[i];if(c==='"'){if(q&&s[i+1]==='"'){v+='"';i++}else q=!q}else if(c===','&&!q){row.push(v);v=""}else if(c==='\n'&&!q){row.push(v.replace(/\r$/,""));rows.push(row);row=[];v=""}else v+=c}if(v||row.length){row.push(v.replace(/\r$/,""));rows.push(row)}return rows}
function fromRows(rows){let o={};rows.forEach((r,i)=>r.forEach((v,j)=>o[refAt(i,j)]=String(v)));return o}
