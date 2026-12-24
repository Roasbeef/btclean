import BtcLean.Impl.ISA.RV64.EvalPayloadSetup
import BtcLean.Script.Interpreter.Skip

/-!
  # First stack copy of a nonempty payload on RV64

  Every nonempty payload is a push. With minimal-data policy off,
  a push through 520 bytes goes directly to the copy helper when
  the main stack starts unallocated. The suffix remains arbitrary.

  Checked claims:
  * The size test reads the difference between the installed pointers.
  * The actual stack helper receives the reader vector, main stack
    and null insertion position, with execution counters unchanged.
  * The allocator pointer is the start of the copy source, and the
    cursor has advanced by exactly the parsed token size.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Payload

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {m : Memory} {response : State → Option State}
  {base sp guard canary data stop ptr : Word} {op : UInt8} {tail rest : List UInt8}
  {token : Script.Token} {r : Nat → Word}

/-- Any successfully parsed nonempty payload has a push opcode. -/
theorem push (parse : Script.Token.read op tail = some (token, rest))
    (pos : 0 < token.data.length) : token.opcode.toNat ≤ 78 := by
  rw [(Script.Token.read_consumes parse).1]
  by_contra! high
  rw [Script.Interpreter.Token.read_of_lt high] at parse
  cases parse
  exact (Nat.lt_irrefl 0 pos).elim

/-- The two vector pointers read by the interpreter give the exact
length of the payload whenever the length fits in one word. -/
theorem lengthOfFits
    (holds : Output.Holds m (sp + 312) ptr (ptr + word token.data.length) token.data)
    (size : token.data.length < 2 ^ 64) :
    (readLE m (sp + 320) 8 - readLE m (sp + 312) 8).toNat = token.data.length := by
  have last := holds.1.2.1
  rw [BitVec.add_assoc] at last
  rw [show readLE m (sp + 320) 8 = ptr + word token.data.length from last, holds.1.1,
    BitVec.add_comm ptr, BitVec.add_sub_cancel, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  omega

/-- The two vector pointers read by the interpreter give the exact
length of the payload for every push within the element limit. -/
theorem length (holds : Output.Holds m (sp + 312) ptr (ptr + word token.data.length) token.data)
    (size : token.data.length ≤ 520) :
    (readLE m (sp + 320) 8 - readLE m (sp + 312) 8).toNat = token.data.length :=
  lengthOfFits holds (by omega)

/-- The checked call passes the original stack object and the vector
with the actual allocated bytes. The cursor points to the suffix. -/
def Ready (p : Permissions) (live : Word → Prop) (base sp guard canary data stop ptr : Word)
    (token : Script.Token) (r : Nat → Word) (m : Memory) (t : State) : Prop :=
  t.pc = base + -0x4b752 ∧ t.regs 1 = base + 1376 ∧ Live r sp t.regs ∧
  t.regs 10 = r 10 ∧ t.regs 11 = 0 ∧ t.regs 12 = sp + 312 ∧
  t.regs 22 = 0 ∧ t.regs 23 = 0 ∧ t.regs 24 = -1 ∧ t.regs 27 = stop ∧
  readLE t.mem (sp + 96) 8 = 0 ∧ readLE t.mem (sp + 72) 8 = 0 ∧
  readLE t.mem (sp + 208) 8 = data + word token.byteSize ∧
  Output.Header t.mem (r 10) 0 0 0 ∧
  Heap.Fresh live p.readable p.writable 0 0 ptr token.data.length ∧
  Output.Holds t.mem (t.regs 12) ptr (ptr + word token.data.length) token.data ∧
  StackCopy.Inputs p live t.mem t.regs (base + -0x4b752) (sp + -112) guard canary ∧
  ∃ heap saved, AfterRead r m heap sp ∧ ExitFrame p saved heap base sp guard canary r ∧
    Kept live sp heap t.mem ∧ Constants r sp data t.mem ∧ t.regs 21 = 0

/-- The copy entry retains the reader references and policy word
for subsequent iterations, along with all the payload arguments. -/
theorem readyWithRefs (prog : Program p m base sp guard canary r data stop (op :: tail))
    (env : Inputs p live m base sp guard data (op :: tail).length)
    (copy : Eval.Copy.Inputs p live m r base sp guard canary)
    (maximum : Span live (base + -0x4b752 + 0x2f9a5a#64) coreRV64VectorMax.size)
    (readable : Span p.readable data (op :: tail).length)
    (small : (op :: tail).length ≤ 10000) (off : r 12 &&& 64 = 0)
    (parse : Script.Token.read op tail = some (token, rest)) (pos : 0 < token.data.length)
    (size : token.data.length ≤ 520)
    (runtime : Runtime p live response base sp ⟨base, r, m⟩) :
    ∃ ptr t, Allocated p live response base sp ptr token.data.length ⟨base, r, m⟩ t ∧
      Ready p live base sp guard canary data stop ptr token r m t ∧
      References t.mem sp ∧ readLE t.mem (sp + 112) 8 = r 12 &&& 64 := by
  obtain ⟨buf, ⟨pc, rs, mem⟩, run, site, ⟨top, gp, tp, stack, obj, err⟩, ok, ver, idx,
    active, last, refs, depth, count, minimal, cursor, opcode, fresh, vec,
    before, saved, frame, exit, kept, mask, zero⟩ := first prog env readable small parse pos runtime
  dsimp only at site top gp tp stack obj err ok ver idx active last refs depth count minimal
  dsimp only at cursor opcode vec kept
  subst pc
  unfold Allocated at run
  have image := run.mapped prog.ready.text prog.ready.exec copy.reserved.image
  have fits : 0 + 1408 ≤ coreRV64EvalScript.size := by decide +kernel
  have mapped := region_mapped image 0 1408
  have fetch := region_span exit.exec.2 fits
  rw [BitVec.add_zero] at mapped fetch
  have ex : TextAccess p base body.size := ⟨exit.exec.1, fetch⟩
  have empty := stackEmpty copy frame kept
  have bound := push parse pos
  obtain ⟨⟨pc, mid, heap⟩, route, dest, _, _, same, keep⟩ :=
    afterRead (r := rs) (n := token.opcode.toNat) mapped
      (top.symm ▸ exit.access) (top.symm ▸ exit.aligned) ok ver active
      (by rw [top, length vec size]; exact size) (by rw [top]; exact opcode) (by omega) ex
  dsimp only at dest same keep
  rw [ite_eq_right (by omega)] at dest
  subst pc heap
  have cur := (keep 2 (by decide)).trans top
  have stk := (keep 9 (by decide)).trans stack
  obtain ⟨⟨pc, next, out⟩, invoke, dest, link, dst, point, src, same, held⟩ :=
    callCopy (r := mid) mapped (cur.symm ▸ exit.access) (cur.symm ▸ exit.aligned)
      (by rw [stk]; exact copy.copy.stackVec.2.1) (by rw [stk]; exact copy.copy.stackVec.2.2.2.1)
      (stk.symm ▸ empty) (cur.symm ▸ refs) (cur.symm ▸ minimal.trans off) ex
  dsimp only at dest link dst point src same held
  subst pc out
  have all := run.append (route.trans invoke)
  have arg := dst.trans stk
  have start := (held 2 (by decide)).trans cur
  rw [cur] at src
  refine ⟨buf, _, all, ⟨rfl, link, ⟨start, ?_, ?_, (held _ (by decide)).trans stk, ?_, ?_⟩,
    arg, point, src, ?_, ?_, ?_, ?_, depth, count, cursor, empty, fresh, ?_,
    setup copy maximum all frame exit kept start link arg point src,
    before, saved, frame, exit, kept, mask, ?_⟩, refs, minimal⟩
  · exact (held _ (by decide)).trans ((keep _ (by decide)).trans gp)
  · exact (held _ (by decide)).trans ((keep _ (by decide)).trans tp)
  · exact (held _ (by decide)).trans ((keep _ (by decide)).trans obj)
  · exact (held _ (by decide)).trans ((keep _ (by decide)).trans err)
  · exact (held _ (by decide)).trans ((keep _ (by decide)).trans ver)
  · exact (held _ (by decide)).trans ((keep _ (by decide)).trans idx)
  · exact (held _ (by decide)).trans ((keep _ (by decide)).trans active)
  · exact (held _ (by decide)).trans ((keep _ (by decide)).trans last)
  · dsimp only
    rw [src]
    exact vec
  · exact (held _ (by decide)).trans ((keep _ (by decide)).trans zero)

/-- A represented base script beginning with a push of 1 to 520 bytes
reaches the linked stack copy with precisely those bytes after a single
reader allocation, when the stack is empty and minimal-data policy is off. -/
theorem ready (prog : Program p m base sp guard canary r data stop (op :: tail))
    (env : Inputs p live m base sp guard data (op :: tail).length)
    (copy : Eval.Copy.Inputs p live m r base sp guard canary)
    (maximum : Span live (base + -0x4b752 + 0x2f9a5a#64) coreRV64VectorMax.size)
    (readable : Span p.readable data (op :: tail).length)
    (small : (op :: tail).length ≤ 10000) (off : r 12 &&& 64 = 0)
    (parse : Script.Token.read op tail = some (token, rest)) (pos : 0 < token.data.length)
    (size : token.data.length ≤ 520)
    (runtime : Runtime p live response base sp ⟨base, r, m⟩) :
    ∃ ptr t, Allocated p live response base sp ptr token.data.length ⟨base, r, m⟩ t ∧
      Ready p live base sp guard canary data stop ptr token r m t := by
  obtain ⟨buf, t, path, args, _⟩ :=
    readyWithRefs prog env copy maximum readable small off parse pos size runtime
  exact ⟨buf, t, path, args⟩

end BtcLean.Impl.ISA.RV64.Eval.Payload
