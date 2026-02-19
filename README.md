---
marp: true
title: Sail Project Example
math: katex
---

![w:220](./sail_logo.png)

# 存在主义危机: 修复 Sail 语言的存在类型在 Lean4 后端的代码生成

**对 Issue #1472 的修复及解决 Sail 存在主义危机的第一次尝试**  
*主讲人：只羊*
Recording: 【只羊 - 存在主义危机:修复Sail语言的存在类型在Lean4后端的代码生成 - 20260211 - 内部分享，仅用于技术交流】 https://www.bilibili.com/video/BV1nxctzAEMD/?share_source=copy_web

---
# Sail 语言介绍
---

# Sail 语言介绍

其主要用于形式化表达处理器的指令集架构（ISA) 的语义

很多架构例如Intel/AMD以及Arm采用自然语言或者伪代码对其指令集架构语义进行描述

描述的精确程度取决于其自然语言和伪代码的表达，容易造成歧义

我们以加法指令为例来看各个指令集手册如何描述其行为

---
# X86 架构
![alt text](x86.png)

X86内存模型歧义问题：https://research.swtch.com/hwmm

---
# Arm 架构
![alt text](image-1.png)
---

---
# Sail 语言描述
<!-- 使用两栏布局，便于在一页内展示较长代码 -->
<style scoped>
.two-columns {
    display: grid;
    grid-template-columns: 1fr 2fr;
    gap: 20px;
    font-size: 0.75em;
}
</style>

<div class="two-columns">
<div>

```OCaml
type xlen       : Int = 64
type xlen_bytes : Int = 8
type xlenbits = bits(xlen)

type regbits = bits(5)

register PC : xlenbits
register nextPC : xlenbits

register Xs : vector(32, dec, xlenbits)

val rX : regbits -> xlenbits
function rX(r) =
    match r {
        0b00000 => EXTZ(0x0),
        _ => Xs[unsigned(r)]
    }

val wX : (regbits, xlenbits) -> unit
function wX(r, v) =
    if r != 0b00000 then {
         Xs[unsigned(r)] = v;
    }

overload X = {rX, wX}
```

</div>
<div>

```OCaml
val MEMr = impure { lem: "MEMr", coq: "MEMr", _ : "read_ram" } : forall 'n 'm, 'n >= 0.
     (int('m), int('n), bits('m), bits('m)) -> bits(8 * 'n)

val read_mem : forall 'n, 'n >= 0. (xlenbits, int('n)) -> bits(8 * 'n)
function read_mem(addr, width) =
        MEMr(sizeof(xlen), width, EXTZ(0x0), addr)

enum iop = {RISCV_ADDI, RISCV_SLTI, RISCV_SLTIU, RISCV_XORI, RISCV_ORI, RISCV_ANDI}

scattered union ast

val decode : bits(32) -> option(ast)
val execute : ast -> unit

union clause ast = ITYPE : (bits(12), regbits, regbits, iop)

function clause decode imm : bits(12) @ rs1 : regbits @ 0b000 @ rd : regbits @ 0b0010011
    = Some(ITYPE(imm, rs1, rd, RISCV_ADDI))

function clause execute (ITYPE (imm, rs1, rd, RISCV_ADDI)) = {
    let rs1_val = X(rs1);
    let imm_ext : xlenbits = EXTS(imm);
    let result = rs1_val + imm_ext;
    X(rd) = result
}



union clause ast = LOAD : (bits(12), regbits, regbits)

function clause decode imm : bits(12) @ rs1 : regbits @ 0b011 @ rd : regbits @ 0b0000011
  = Some(LOAD(imm, rs1, rd))

function clause execute(LOAD(imm, rs1, rd)) = {
    let addr : xlenbits = X(rs1) + EXTS(imm);
    let result : xlenbits = read_mem(addr, sizeof(xlen_bytes));
    X(rd) = result
}



```

</div>
</div>

</div>
</div>

---

## Sail 语言架构图

![w:825](./overview-sail.png)

RISC-V黄金标准：https://github.com/riscv/sail-riscv

---
# Sail：Lean 4, You're Not Invited! 💔

![w:250](./you-can't-play-with-us-alice.gif)
---

---

# 当 Lean 4 遇见 Sail

Lean 是一个基于依赖类型（dependent type）函数式编程语言和证明助手，而 Lean 4 是在2021年才发布新语言
Sail 最初并未讲 Lean 4 纳入后端生成版图，因此 Lean 4 的开发要滞后于 Sail 原生支持的 Coq 证明语言
同时 Lean 4 后端 1600~ Loc 生成代码中存在一些 TODOs 和 bugs，还有很大的开发空间

![](./TODOs.png)
#### Lean 4 工业界的应用：
形式化 MLIR: https://github.com/opencompl/lean-mlir
Rust 形式化验证：https://lean-lang.org/use-cases/aeneas/

---
# Sail 仓库 Issue #1472

https://github.com/rems-project/sail/issues/1472
---
---

<!-- Issue 截图：全屏展示 -->
![](./issue1472.png)
---

---

## 编译失败原因 

问题中出现问题的语句
```OCaml
type fp_bits = { 'n, 'n in {16, 32, 64, 128}. bits('n) } /* Floating-point in bits. */
```
被编译为
```lean4
abbrev fp_bits := (BitVec _)

-- BitVec 定义如下
inductive BitVec (n : Nat) { ... }
```
因为 n 在这里有无限种可能 n $\in$ (1...max)，所以 Lean 并不能自动推理具体是哪个值

---
# 如何定义 { 'n, 'n in {16, 32, 64, 128}. bits('n) } ？

---
```OCaml
type fp_bits = { 'n, 'n in {16, 32, 64, 128}. bits('n) }
```
这段代码在 Sail 手册中未给出具体示例, 但其可被下列语法定义
```Sail
<atomic_typ> ::= <typ_var> | { NUMBER (, NUMBER)* } | { <kopt> , <typ> . <typ> } | <id> <tyarg> | ... ...

<kopt> ::= ... ...
         | <typ_var>

<typ_var> ::= TYPE_VARIABLE

<typ> ::= if <infix_typ> then <infix_typ> else <typ>
        | <infix_typ>

<infix_typ> ::= <prefix_typ_op> <postfix_typ> (<op> <prefix_typ_op> <postfix_typ>)*

<prefix_typ_op> ::= epsilon | 2^ | - | *

<op> ::= OPERATOR | - | | | ^ | * | in

<postfix_typ> ::= <atomic_typ>

<tyarg> ::= ( <typ_list> )
```

https://github.com/muthukumarse/books/blob/master/Dragon%20Book%20Compilers%20Principle%20Techniques%20and%20Tools%202nd%20Edtion.pdf

---
根据语法进行简单语义推断

```OCaml
{ 'n, 'n in {16, 32, 64, 128}. bits('n) }

'n 是类型变量，'n in {16, 32, 64, 128} 用来限制类型 'n，bits('n) 为返回类型
```
存在某个 'n，它取值于 {16, 32, 64, 128}，并且返回一个位宽为 'n 的 bitvector

Sail 中用 Kind 来表示类型的类型，所以这是 n' 是一个类型变量，而不是一个具体的运行时数值

```OCaml
<kind> ::= Int | Type | Order | Bool
```

> Sail has three different kinds of types, which we denote as Int, Bool, and Type. The Int kind is for type-level integers. （Order 不参与计算，只用来表示大小端）

---
手册中提到 Sail 语法由 Menhir 生成语法解析器，将 Sail 转化为抽象语法树
我们可以通过 src/lib/parser.mly 中的抽象语法树来验证我们对存在类型的想法
```OCaml
atomic_typ: ... ...
  | Lcurly kopt_list Dot typ Rcurly
    { mk_typ (ATyp_exist ... ...) $startpos $endpos}
  | Lcurly kopt_list Comma typ Dot typ Rcurly
    { mk_typ (ATyp_exist (... ...)) $startpos $endpos }
```

我们可以看到 ATyp_exist 类型是 Sail 语言的目标生成类型

---

# Lean 4 和依赖类型

---

最简单的说，依赖类型是指 类型可以依赖值

```lean
inductive Vector (α : Type) : Nat → Type where
    | nil  : Vector α 0
    | cons : α → Vector α n → Vector α (n+1)
```
Nat 可以从类型层面记录一个 Vec 的长度

```lean
def empty   : Vector Bool 0 := nil
def oneBool : Vector Bool 1 := cons true nil
def twoBools: Vector Bool 2 := cons true (cons false nil)
```

<!--
依赖类型可以保证此 Vector 不会出现越界问题
Fin 类型可以限定一个自然数的大小

```lean
structure Fin (n : Nat) where
    val  : Nat
    isLt : LT.lt val n     -- LT stands for Lower Than; this reads as 'val < n'
```

它携带一个自然数 val，以及此自然数小于参数 n 的证明, 所以我们可以定义
```lean
def get: Fin n → Vector α n → α
    | ⟨0    , h⟩, .cons x xs ⇒ x
    | ⟨i + 1, h⟩, .cons x xs ⇒ get ⟨i, Nat.le_of_succ_le_succ h⟩ xs
``` 
此方式禁止任何超过 Vector 长度的索引来获取值

```lean
def length: Vector α n → Nat := λ _ ⇒ n
```
-->

---

同理，issue 中的代码 { 'n, 'n in {16, 32, 64, 128}. bits('n) }
这个值的类型是 bits('n)，而 bits('n) 依赖于 'n 的取值
综上所述Lean中的 Sigma 类型可以同时解决 存在 和 依赖 的问题

一个可行的编译目标为
```lean
def Width : Type :=
  { n : Nat // n = 16 ∨ n = 32 ∨ n = 64 ∨ n = 128 }

Σ w : Width, BitVec w.val
```

**Sigma Types** ($\Sigma$): Define pairs. If $p:\Sigma (x:A),B(x)$, then $p$ is a pair $\langle a,b\rangle$ where $a:A$ and $b:B(a)$.

**Usage**: Used for subsets or existentials, e.g., `{ p : Nat × Nat // p.2 > 0 }`.

**Notation**: `(x : A) × B x` or `Σ x : A, B x`

---
# Sail 存在类型的 Coq 实现
---
Coq 后端为 Sail 原生支持，所以我们可以先去调查 Coq 的实现
通过之前解析出 AST 的结构，我们可以很容易定位到 Coq 后端的位置
在文件 src/sail_coq_backend/pretty_print_coq.ml 的 doc_typ_fns 函数中
```OCaml
| Typ_exist (kopts, nc, ty') -> begin
        match relevant_existential_vars ctx env kopts ty' with
        | [], ty'' -> atomic_typ atyp_needed ty''
        | kopts_to_print, ty'' ->
            let inner = atomic_typ false ty'' in
            let pp =
              List.fold_left
                (fun d kopt -> braces (doc_var ctx (kopt_kid kopt) ^^ space ^^ ampersand ^^ space ^^ d))
                inner kopts_to_print
            in
            (* TODO: why is the type scope necessary, and can we get rid of it? *)
            pp ^^ string "%type"
      end
```

nc (numeriacal constraint) 为死代码

---
运行下列代码可查看 Coq 输出
```bash
sail --coq --coq-output-dir <coq_cir> <sail file>
```
Sail 代码
```OCaml
type is_fp_bits('n) -> Bool = 'n in {16, 32, 64, 128}
type fp_bits = { 'n, is_fp_bits('n) . bits('n) }
```
生成的 Coq （Rocq） 代码

```OCaml
Definition is_fp_bits (n : Z) : bool := member_Z_list n [16; 32; 64; 128].
#[export] Hint Unfold is_fp_bits : sail.

Definition fp_bits : Type := {n & (bits n)}%type
```

Contraint 缺失？

---

Constraint (nc) 被忽略的原因 (Sail 仓库 Issue #1612)

![](./constraint.png)


<style scoped>
blockquote {
    font-size: 0.75em;
}
</style>

> This project provides Lean tactics to discharge goals into SMT solvers. It is under active development and is currently in a beta phase. While it is usable, it is important to note that there are still some rough edges and ongoing improvements being made. https://github.com/ufmg-smite/lean-smt


所以我们提前简化了一半问题（不用考虑 constraint ）

---

忽略掉 constraint 我们可以将 
```
type fp_bits = { 'n, is_fp_bits('n) . bits('n) }
```
写为
```lean
Σ w : Nat, BitVec w
或者
Sigma (fun w : Nat => β w)
```

省去了 subtype 的定义和使用

---

# Sail 存在类型的 Lean 4 实现

---

Sail 语言的 Lean 4 后端目前对打印存在类型的实现
```OCaml
| Typ_exist (kids, _, typ) ->
      let ctx =
        List.fold_left
          (fun ctx (KOpt_aux (KOpt_kind (_, kid), annot)) ->
            add_single_kid_id_rename ctx (Id_aux (Id "_lean_wildcard", annot)) kid
          )
          ctx kids
      in
      doc_typ ctx typ
```
此代码利用 Lean 4 的自动推理机制



---
# 第一次修复

上游很快对 Issue #1472 进行了修复
fp_bits 是 float/common.sail 中的代码，属于标准库的一部分
快速跳过此问题防止程序崩溃是可行方法之一

![](./fixme.png)

FIXME!

---
# 第二次修复
通过模仿 Coq 代码自动生成的设计
我们将 Lean 4 自动推理换为我们之前定义的 Sigma Type

```OCaml
| Typ_aux (Typ_exist (kopts, _, body), _l) ->
    (* Copied from Coq backend. *)
    let body_doc = doc_typ ctx body in
    List.fold_right
        (fun kopt acc ->
            let kid = kopt_kid kopt in
            string "Sigma" ^^ space ^^ parens (string "fun " ^^ doc_kid ctx kid ^^ space ^^ string "=>" ^^ space ^^ acc)
        )
        kopts body_doc
```
---

编译及安装后运行下列指令
```bash
sail --lean --lean-output-dir <lean directory> <sail file>
```

Sail 文件中代码如下
```OCaml
type fp_bits = { 'n, 'n in {16, 32, 64, 128}. bits('n) } /* Floating-point in bits. */
type fp_bits_x2 = { 'n, 'n in {16, 32, 64, 128}. (bits('n), bits('n)) } /* Floating point x2 tuple */
```
可被编译为
```lean
abbrev fp_bits := Sigma (fun k_n => (BitVec k_n))
abbrev fp_bits := Sigma (fun k_n => ((BitVec k_n) × (BitVec k_n))
```

---

# 回归测试
编译并安装后，在 Lean 的测试文件夹下运行 run_test.py 脚本 （test/lean/run_test.py）
emmm...... 喜提报错

![](./sail_error.png)

---
具体例子 Sail 仓库的 Issue #1136

```OCaml
let x : {'n, 'n >= 2. bits('n)} = config foo.bar
```
我们的将其编译为
```lean
let xs : Sigma (fun k_n => (BitVec k_n)) := #v["D", "C", "B", "A"]
```

例如 {'n, 'n >= 2. bits('n)}, 右侧返回 bits 时 Sail 可以直接推测类型，所以 Sail 实际上认为 bits('n) 和 { 'n, 'n >= 2. bits('n)} 是等价的
实际上 Sigma Type 可以用来表示但并不等价
在右侧已知长度的情况下，我们可以用 let x : _ 来直接推断出变量的类型
这是为什么上游将所以存在类型转换为自动推断
但即便如此，Lean 4 推断出来的类型也是 BitVec (n) 而不是 (n : Nat, BitVec (n))

---

我们根据 Sail 的行为推断

```OCaml
let x : {'n, 'n >= 2. bits('n)} = config foo.bar
```

其中 config foo.bar 返回的类型为 bits (4) Sail 的类型检查器是允许这种操作的，左边是存在类型，右边是bits

而Lean4与之相反，Lean4的Sigma类型要求 config foo.bar 必须返回 <4, BitVec (4)>, Lean4要求返回一个对 (笛卡尔积)，而不是单一的类型

所以问题出现在Sail语言和Lean4类型不匹配，config foo.bar 被直接翻译为了 BitVec(4)

所以我们推测 Sali 在大多数情况下没有对 bits(n) 和 ∃ n, n >= 2 ∧ bits(n) 进行区分

应当在 Lean 4 后端保留一部分 _ 进行自动推断

---

# 第三次修复

由于 Sail 的类型设计本身和 Lean 4 不合，我们尽量只在不得不加入 Sigma 类型时加入，而其他时间使用 _ 自动推理

因为 abbrev 用来表达类型的简写，所以当仅有存在类型时，Lean 不可能通过上下文对数值进行推断，此时我们必须引入 Sigma Type

```
abbrev fp_bits := BitVec (_) -- 没办法推断类型 
```

正确编译结果应该为
```
abbrev fp_bits := Sigma (fun k_n : Nat => (BitVec k_n))
```

---
![](./pr.png)

---



这个补丁可以暂时修复 Issue #1472，相比于直接跳过 fp_bits 的生成，此 PR 规定了 fp_bits 的必要类型

![](./CI.png)
![](./new_test.png)

---

# Sail 语言的存在主义危机

---

![](./feedback.png)

---
```OCaml
/* Functions which return
   1. a straightforward existential, which should be translation to a dependent pair
   2. a parametric function that gets instantiated by something that will be a dependent pair
   2 isn't supported at the moment because the type checker unpacks all of the existentials in
   the argument, so it's difficult to tell apart from 3.
 */

val f : int -> {'n, 'n > 0. (int('n), bits('n))}

function f(x) =
  if x > 0 then (x, sail_ones(x))
  else (1, 0b0)

function use_f() -> unit = {
  let (xx, xv) = f(x); // Unpack using Proj2 in Coq.
}

/* Not supporting for now

val snd : forall ('s 't : Type). ( ('s, 't) ) -> 't
function snd( (_, t) ) = t

function use_snd() -> unit = {
  let x : (int, bits(8)) = (10, 0x23);
  assert(snd(x) == 0x23);
  let y : (int, {'n, 8 >= 'n > 0. bits('n)}) = (11, 0x45);
  assert(sail_zero_extend(snd(y), 8) == 0x45);
}
*/

```

---

## 存在类型在 AST 中的表示

在 Sail 的抽象语法树中，存在类型定义如下：

```OCaml
Typ_exist of kids * nc * typ
```

- `kids`: 类型变量列表
- `nc`: 数值约束 (numerical constraint)
- `typ`: 实际类型体

---

## Type Checker 对存在类型的处理策略

观察 `src/lib/type_check.ml` 中的代码：

**策略一：消除存在量词**
```OCaml
| Typ_exist (_, _, typ) -> typ_constraints typ
```
直接提取内部类型，忽略存在量词

**策略二：保持结构不变**
```OCaml
| Typ_exist (kids, nc, typ) ->
    Typ_aux (Typ_exist (kids, nc, rep_typ typ), l)
```
递归处理内部类型，但保留存在类型结构

---

## 问题的根源

**Sail 的宽松类型系统**
- Type Checker 允许在多数情况下忽略存在量词
- `bits(n)` 和 `∃n. bits(n)` 被视为等价
- 自动解包 (unpacking) 存在类型

**Lean 4 的严格类型系统**
- 严格区分 `BitVec n` 和 `Σ (n : Nat), BitVec n`
- 要求显式构造和解构 Sigma 类型
- 无法自动对齐 Sail 的隐式转换

**结论**: 两种类型系统的设计哲学存在根本差异，难以完全对齐

---

# 后续工作

---

## Lean 4 后端的现状与挑战

- Lean 4 后端目前处于**早期开发阶段**，许多核心功能尚未完善
- 相比之下，Coq 后端的存在类型支持更加成熟：
    - PR #1302 (2025) 引入了依赖类型 (Sigma 类型) 支持
    - Commit 2ee7b9b 实现了类型自动推理机制

---

## 技术难点

当前 Lean 4 后端面临的主要技术障碍：

1. **缺少智能编译策略**
     - 无法自动判断何时将存在类型编译为 `_` (自动推理)
     - 无法自动判断何时编译为 Sigma 类型 (依赖类型)

2. **完整支持的代价高昂**
     - 全面支持 Sigma 类型需要修改约 500 行代码
     - 需要对前端 TypeChecker 进行深度改造

---

## 优先级考量

**为什么暂不深入优化存在类型？**

- 存在类型在 Sail 语言中**使用频率较低**
- 当前阶段应优先完善更基础、更常用的功能
- 待 Lean 4 后端基础设施成熟后再系统性解决

---

## 感谢大家！

欢迎提问
