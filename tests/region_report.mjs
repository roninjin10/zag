// Exercise the shipped offline script without a browser or network dependency.
import { readFileSync } from "node:fs";
import assert from "node:assert/strict";
import vm from "node:vm";

class Element {
    constructor(tag) {
        this.tag = tag;
        this.value = this.textContent = "";
        this.children = [];
        this.events = {};
    }
    append(...nodes) {
        for (const n of nodes) {
            this.children.push(n);
            n.parentElement = this;
        }
    }
    add(node) { this.append(node); }
    replaceChildren() { this.children = []; }
    get firstChild() { return this.children[0]; }
    get childElementCount() { return this.children.length; }
    addEventListener(type, fn) { this.events[type] = fn; }
    get text() { return this.textContent + this.children.map(c => c.text).join(" "); }
    get opened() { return this.open ? 1 + this.children.reduce((n, c) => n + c.opened, 0) : 0; }
}

for (const path of process.argv.slice(2)) {
    const html = readFileSync(path, "utf8");
    const nodes = new Map([...html.matchAll(/id="(\w+)"/g)].map(m => [m[1], new Element(m[1])]));
    const $ = id => nodes.get(id);
    new Element("details").append($("otherTitle"));
    $("report").textContent = html.split('id="report">')[1].split("</script>")[0];
    const data = JSON.parse($("report").textContent);
    const script = html.split("<script>")[1].split("</script>")[0];
    vm.runInNewContext(script, { document: { getElementById: $, createElement: tag => new Element(tag) },
        Option: class extends Element { constructor(name, value) { super("option"); this.textContent=name; this.value=value; } } });
    assert.equal($("status").textContent, data.replay ? "Kernel replayed · conditional" : "Plan only · no proofs checked");
    if (data.focus) {
        assert.equal($("file").value, data.focus[0]);
        assert.match($("results").text, /dst_off \+ i/);
        assert.match($("results").text, /18446744073709551615/);
        assert.ok($("results").firstChild.opened >= 2);
    }
    $("reset").events.click();
    assert.equal($("results").childElementCount, Object.keys(data.declarations).length);
    $("query").value = "verified_evm_mem.zig:153";
    $("query").events.input();
    assert.match($("count").text, /^1 declaration in /);
    assert.match($("results").text, /L153 · read mem/);
    assert.doesNotMatch($("results").text, /L147 · read mem/);
    const site = data.sites.find(s => s[0].endsWith("verified_evm_mem.zig") && s[2] === 153 && s[3] === "read mem");
    $("query").value = "#" + site[4][0];
    $("query").events.input();
    assert.match($("results").text, /memmoveBytes/);
    assert.match($("results").text, /L153 · read mem/);
    $("query").value = "verified_evm.zig:344";
    $("query").events.input();
    assert.equal($("callList").childElementCount, 1);
    const call=$("callList").firstChild;
    call.events.toggle();
    assert.match(call.text, /→ evmRun/);
    if(data.replay) {
        assert.match(call.text,/Zig syntax · identifier · declaration L325 · call bytes/);
        assert.equal(data.call_syntax.length,320);
    } else assert.doesNotMatch(call.text,/Zig syntax/);
    assert.match(call.text, /Callee return · initialized mem on return/);
    assert.match(call.text, /Caller · requires evmRun capacity stack/);
    const proof=call.children[1].children.find(d=>d.events.toggle);
    proof.open=true;
    proof.events.toggle();
    assert.match(proof.text,/Show /);
    assert.match($("assumptions").text,/no whole-build call graph/);
    $("query").value = "pushHandler";
    $("query").events.input();
    assert.match($("results").text, /pushHandler/);
    $("mode").value = "uncovered";
    $("mode").events.change();
    assert.doesNotMatch($("results").text, /With obligations/);
    $("reset").events.click();
    for (const file of $("results").children) {
        for (const fn of file.children.filter(x => x.className === "fn")) {
            fn.open = true;
            fn.events.toggle();
            for (const site of fn.children[1].children.filter(x => x.events.toggle)) {
                site.open = true;
                site.events.toggle();
            }
        }
        assert.doesNotMatch(file.text, /\bundefined\b \d|\d undefined \b/);
    }
    $("otherTitle").parentElement.events.toggle();
    assert.equal($("other").childElementCount, data.other_src_zig_files.length);
    console.log("Report interactions passed", path);
}
