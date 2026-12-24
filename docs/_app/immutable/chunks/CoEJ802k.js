import{a as u,f as b}from"./Bu-TWZrX.js";import"./DY-n03l9.js";import{p as z,s as m,c as B,a8 as v,n as x,r as I,t as _,N as h,z as N,a as j,f as q}from"./1v7Msf3L.js";import{s as y}from"./DnGFw-rn.js";import{p as n,i as D}from"./jYpCSpHi.js";import{s as k,a as F,b as G}from"./gVqmR7AA.js";import{i as H}from"./Da_Oyc2e.js";import"./Dhrx1ILH.js";var J=b(`
		<legend class="svelte-16us0hc"> </legend>
	`,1),K=b(`<pre class="svelte-16us0hc">
	<!>
	
	
	<code data-trim="" data-noescape="" data-auto-animate="" style="white-space: pre-wrap"> </code>
</pre>`);function X(i,e){z(e,!1);let t=n(e,"key",8),s=n(e,"id",8,null),a=n(e,"code",8),r=n(e,"lines",8,null),d=n(e,"language",8,"lean");const E=n(e,"hasError",8,!1)()?"red":"black";H();var l=K(),f=m(B(l));{var A=p=>{var g=J(),C=m(q(g)),S=v(C,!0);x(),_(()=>y(S,t())),u(p,g)};D(f,p=>{t()&&p(A)})}var c=m(f,2),w=v(c,!0);x(),I(l),_(()=>{k(l,"data-id",s()),F(l,`--edge-color: ${E}`),k(c,"data-line-numbers",r()||null),G(c,1,`language-${d()??""}`),y(w,(h(a()),h(t()),N(()=>a()[t()])))}),u(i,l),j()}const Y="--- snippet ",L=/--- snippet (?<key>.*)\n/g,M=/--- end/;function Z(i){const e=Array.from(Array.from(i.matchAll(L)).map(a=>({lead:a[0].length,index:a.index,key:a.groups.key}))).sort((a,r)=>a.index-r.index);var t={};for(const[a,r]of e.entries()){const d=a<e.length-1?e[a+1].index:i.length;var s=i.slice(r.index+r.lead,d);const o=s.match(M);o!=null&&(s=s.slice(0,o.index)),t[r.key]=s}return t}export{X as C,Y as a,Z as d};
