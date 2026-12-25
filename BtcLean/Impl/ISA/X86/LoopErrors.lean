import BtcLean.Impl.ISA.GoSpent
import BtcLean.Impl.ISA.LoopTable
import BtcLean.Impl.ISA.X86.GoBlocks
import BtcLean.Impl.ISA.X86.LoopErrorCode
/-!
  # The errors that btcd's x86-64 loop builds itself

  executeOpcode and the dispatcher build a script error in the same way. A block
  joins a message, or it uses a constant message. It stores the code and the
  message in its frame and lets the runtime convert them to an interface value.

  Checked claims:
  * A block that asks for the conversion gets back the frame that it had.
  * The same holds for a block that joins the name of the opcode to its message
    first.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (InData amdData record word)

variable {p : Permissions} {lib : Library} {H : GoHeap} {L : Layout} {a : StackArea}
  {sp g link base text : Word} {depth d cost off next last slot len : Nat} {I : Word → Prop}
  {start first m heap : Memory} {l : Fields} {s : State} {code : Array (BitVec 8)}
  {post : State → Prop} {op : UInt8}

/-- A frame below the stack pointer of a caller, at any time. -/
theorem Kept.under (f : GoFrame p H a g I start m) (deep : L.frame + d ≤ a.depth)
    (top : 8 + L.args ≤ a.top) (even : L.frame % 8 = 0) :
    Kept p H L (a.sp - word L.frame) g d I start m [(L.frame, 8, readLE m a.sp 8)] 0 m where
  frame := f.callee (k := L.frame) (d := d) (top := L.top) deep
    (by unfold Layout.top; omega) even
  effect := .refl
  holds q mem := by
    obtain rfl := List.mem_singleton.mp mem
    exact congrArg (readLE m · 8) (BitVec.sub_add_cancel _ _)
  inside q mem := by
    obtain rfl := List.mem_singleton.mp mem
    unfold Layout.top
    dsimp only
    omega

/-- The changes in such a frame as the caller sees them. -/
theorem Kept.over (f : GoFrame p H a g I start m)
    (h : Kept p H L (a.sp - word L.frame) g d I start m l cost heap) (deep : L.frame ≤ a.depth) :
    GoSpent H a.sp [(a.sp + word 8, L.args)] cost m heap := by
  have e : GoEffect p writerAssert H a.sp [(a.sp + word 8, L.args)] cost m heap := by
    refine f.lift (k := L.frame) deep h.effect fun r mem => ?_
    simp only [Layout.area, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact .inl (.refl _)
    refine .inr ⟨_, List.mem_singleton_self _, ?_⟩
    rw [word, word, word, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]
    exact .refl _
  exact ⟨e.grown, e.kept⟩

namespace Loop

open BtcLean.Impl.ISA.Loop (OpTable)

/-- From offset `off` the block stores an error value at the offset `slot` of
its frame and calls the conversion, which returns to offset `next`. -/
def Fills (base : Word) (code : Array (BitVec 8)) (L : Layout) (off next slot : Nat) : Prop :=
  ∀ {p : Permissions} {H : GoHeap} {sp g link : Word} {depth cost : Nat} {I : Word → Prop}
    {start first : Memory} {s : State},
    Linked p I start (base, code) → Canonical p → 8 ≤ depth →
    Kept p H L sp g depth I start first [(L.frame, 8, link)] cost s.mem →
    Runs (base + word off) sp g s →
    CheckedArrives p s fun u => ∃ m x y z,
      Kept p H L sp g depth I start first
        [(slot + 16, 8, z), (slot + 8, 8, y), (slot, 8, x), (L.frame, 8, link)] cost m ∧
      Enters btcdAMD64ConvTBase (base + word next) sp g m u ∧
      u.regs 0 = btcdAMD64ScriptErrorTypeBase ∧ u.regs 3 = sp + word slot

/-- From offset `off` the block joins the constant string `text` and the name of
the opcode in RBX. The call returns to offset `next`. -/
def AsksTwo (base : Word) (code : Array (BitVec 8)) (L : Layout) (off next : Nat) (text : Word)
    (len : Nat) : Prop :=
  ∀ {p : Permissions} {H : GoHeap} {sp g link op : Word} {depth cost : Nat} {I : Word → Prop}
    {start first : Memory} {s : State},
    Linked p I start (base, code) → Canonical p → 8 ≤ depth →
    Kept p H L sp g depth I start first [(L.frame, 8, link)] cost s.mem →
    Runs (base + word off) sp g s → s.regs 3 = op →
    Span p.readable (op + 8) 8 → Span p.readable (op + 16) 8 →
    CheckedArrives p s fun u =>
      Enters btcdAMD64ConcatString2Base (base + word next) sp g s.mem u ∧ u.regs 0 = 0 ∧
      u.regs 3 = text ∧ u.regs 1 = word len ∧ u.regs 7 = readLE s.mem (op + 8) 8 ∧
      u.regs 6 = readLE s.mem (op + 16) 8

/-- The block gets back its frame and the error. -/
theorem fail_fill (e : ErrorCode p lib H d I start) (linked : Linked p I start (base, code))
    (user : Canonical p) (fills : Fills base code L off next slot)
    (canonical : (base + word next).toNat < 2 ^ 47) (deep : 8 + d ≤ depth)
    (inside : 16 ≤ slot ∧ slot + 24 ≤ L.frame)
    (b : Kept p H L sp g depth I start first [(L.frame, 8, link)] cost s.mem)
    (run : Runs (base + word off) sp g s) (room : cost + H.charge 24 ≤ H.room first)
    (go : ∀ t, Runs (base + word next) sp g t →
      Kept p H L sp g depth I start first [(L.frame, 8, link)] (cost + H.charge 24) t.mem →
      Served p lib post t) : Served p lib post s := by
  refine .block (fills linked user (by omega) b run)
    fun u ⟨m, x, y, z, k, enters, tag, place⟩ => ?_
  have at_off (j : Nat) : sp + word slot + word j = sp + word (slot + j) := by
    rw [word, word, word, BitVec.ofNat_add, BitVec.add_assoc]
  have avoid : Avoid [(slot + 16, 8, z), (slot + 8, 8, y), (slot, 8, x), (L.frame, 8, link)]
      [(0, 16)] L.top := by
    simp only [Avoid, Layout.top, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq]
    omega
  refine k.box e.boxes enters e.box deep canonical e.type tag place inside.1
    (by unfold Layout.top; omega) ⟨k.holds _ (.tail _ (.tail _ (.head _))),
      (congrArg (readLE m · 8) (at_off 8)).trans (k.holds _ (.tail _ (.head _))),
      (congrArg (readLE m · 8) (at_off 16)).trans (k.holds _ (.head _))⟩ room avoid (by omega)
    fun t run k _ => go t run (k.forget fun q mem => ?_)
  obtain rfl := List.mem_singleton.mp mem
  exact .tail _ (.tail _ (.tail _ (.head _)))

/-- The same for a block that joins the name of the opcode to its message. -/
theorem fail_two (e : ErrorCode p lib H d I start) (linked : Linked p I start (base, code))
    (user : Canonical p) (asks : AsksTwo base code L off next text len)
    (fills : Fills base code L next last slot) (known : InData amdData text (word len))
    (short : len ≤ 40) (canonical : (base + word next).toNat < 2 ^ 47)
    (canonical' : (base + word last).toNat < 2 ^ 47) (deep : 8 + d ≤ depth)
    (inside : 40 ≤ slot ∧ slot + 24 ≤ L.frame)
    (b : Kept p H L sp g depth I start first [(L.frame, 8, link)] cost s.mem)
    (run : Runs (base + word off) sp g s) (at_ : s.regs 3 = record btcdAMD64OpcodesBase op)
    (table : OpTable p I btcdAMD64OpcodesBase start)
    (room : ∀ n ≤ 128, cost + (H.charge n + H.charge 24) ≤ H.room first)
    (go : ∀ n ≤ 128, ∀ t, Runs (base + word last) sp g t →
      Kept p H L sp g depth I start first [(L.frame, 8, link)] (cost + (H.charge n + H.charge 24))
        t.mem → Served p lib post t) : Served p lib post s := by
  have read (o : Word) (fits : o.toNat + 8 ≤ 32) :
      Span p.readable (record btcdAMD64OpcodesBase op + o) 8 := by
    simpa using (table.read op).field o.toNat 8 fits
  have same (o : Word) (fits : o.toNat + 8 ≤ 32) :
      readLE s.mem (record btcdAMD64OpcodesBase op + o) 8 =
        readLE start (record btcdAMD64OpcodesBase op + o) 8 := by
    refine b.frame.read ?_
    simpa using (table.fixed op).field o.toNat 8 fits
  obtain ⟨name, _, size⟩ := e.names op
  refine .block (asks linked user (by omega) b run at_ (read 8 (by decide)) (read 16 (by decide)))
    fun u ⟨enters, zero, at1, len1, at2, len2⟩ => ?_
  have small : (word len).toNat = len := Nat.mod_eq_of_lt (by omega)
  rw [same 8 (by decide)] at at2
  rw [same 16 (by decide)] at len2
  have total : len + (readLE start (record btcdAMD64OpcodesBase op + 16) 8).toNat ≤ 128 := by
    omega
  have pay := room _ total
  refine PayToHash.concat_call e.joins b enters e.join deep canonical zero at1
    ((congrArg _ len1).trans small) at2 (congrArg _ len2)
    (by have := known.span e.data; rwa [small] at this) (name.span e.data) (by omega) (by
      simp only [Avoid, Layout.top, List.mem_cons, List.not_mem_nil, or_false, forall_eq]
      omega) (by omega) fun t run k => ?_
  refine fail_fill e linked user fills canonical' deep ⟨by omega, inside.2⟩ k run (by omega)
    fun u run k => go _ total u run ?_
  rwa [Nat.add_assoc] at k

end Loop

end BtcLean.Impl.ISA.X86
