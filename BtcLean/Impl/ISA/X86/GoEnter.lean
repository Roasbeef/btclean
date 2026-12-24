import BtcLean.Impl.ISA.GoOwned
import BtcLean.Impl.ISA.GoSource
import BtcLean.Impl.ISA.LegacySerializerImages
import BtcLean.Impl.ISA.TaprootImages
import BtcLean.Impl.ISA.X86.GoRuns

/-!
  # The call of a Go library function from x86-64 code

  A CALL stores the return address below the stack pointer of the caller. The
  function may use the words above this address to spill its arguments. Go
  keeps the goroutine in R14 and zero in the vector register XMM15.
  After the return only the stack pointer, the goroutine register and the zero
  register have known values, apart from the results.

  Checked claims:
  * A CALL into linked code gives the entry of the library function.
  * After the return the caller has its stack pointer back.
  * The effect of the function on the frame of its caller includes the store of
    the return address.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- Every address with a permission lies in the low canonical half. -/
def Canonical (p : Permissions) : Prop :=
  ∀ x, p.readable x ∨ p.writable x ∨ p.executable x → x.toNat < 2 ^ 47

/-- The entry of a library function with `depth` bytes of stack and `slots`
bytes from the return address upwards. -/
structure GoEnter (p : Permissions) (H : GoHeap) (depth slots : Nat) (base : Word)
    (code : Array (BitVec 8)) (I : Word → Prop) (start : Memory) (s : State) : Prop where
  /-- Execution is at the linked entry. -/
  run : Runs base (s.regs 4) (s.regs 14) s
  /-- The entry bytes are loaded. -/
  loaded : Mapped base code s.mem
  /-- The return address is canonical. -/
  canonical : (readLE s.mem (s.regs 4) 8).toNat < 2 ^ 47
  /-- The stack has room, and the inputs of the caller lie elsewhere. -/
  frame : GoFrame p H ⟨s.regs 4, depth, slots⟩ (s.regs 14) I start s.mem

/-- The control state after the return. -/
def Back (s t : State) : Prop :=
  Runs (readLE s.mem (s.regs 4) 8) (s.regs 4 + 8) (s.regs 14) t

/-- The library serves this call, and every reply has the stated result. -/
def Answers (lib : Library) (s : State) (result : State → Prop) : Prop :=
  lib.ready s ∧ (∃ t, lib.reply s t) ∧ ∀ t, lib.reply s t → result t

/-- Linked code that a routine runs. It is executable, it belongs to the
inputs, and its bytes are loaded. -/
def Linked (p : Permissions) (I : Word → Prop) (start : Memory) (t : Word × Array (BitVec 8)) :
    Prop := UserSpan p.executable t.1 t.2.size ∧ Span I t.1 t.2.size ∧ Mapped t.1 t.2 start

/-- The assertion of the digest type to io.Writer in DoubleHashRaw and in the
BIP341 signature hash. -/
def writerAssert : GoAssert where
  cells := [btcdAMD64WriterAssertBase, btcdAMD64TaprootWriterAssertBase]
  type := btcdAMD64ShaDigestPointerTypeBase
  hash := 0xdd48ddc6
  write := btcdAMD64ShaWriteBase

/-- A CALL from the frame `sp` to `base` with the return address `ret`. -/
def Enters (base ret sp g : Word) (m : Memory) (u : State) : Prop :=
  Runs base (sp - 8) g u ∧ u.mem = storeLE 8 m (sp - 8) ret

variable {p : Permissions} {lib : Library} {s t u : State} {result post : State → Prop}
  {H : GoHeap} {I : Word → Prop} {m start heap : Memory} {sp g base ret : Word}
  {code : Array (BitVec 8)} {depth top d slots cost n : Nat} {rs qs : List (Word × Nat)}

/-- A permitted range is a permitted range of user addresses. -/
theorem Canonical.read (h : Canonical p) (span : Span p.readable base n) :
    UserSpan p.readable base n := span.mono fun x r => ⟨h x (.inl r), r⟩

/-- A writable range is a writable range of user addresses. -/
theorem Canonical.write (h : Canonical p) (span : Span p.writable base n) :
    UserSpan p.writable base n := span.mono fun x r => ⟨h x (.inr (.inl r)), r⟩

/-- The run continues from every return. -/
theorem Answers.run (h : Answers lib s result) (next : ∀ t, result t → Served p lib post t) :
    Served p lib post s :=
  .call h.1 h.2.1 fun t reply => next t (h.2.2 t reply)

/-- Linked code is loaded during the whole routine. -/
theorem Linked.now {a : StackArea} {t : Word × Array (BitVec 8)} (h : Linked p I start t)
    (f : GoFrame p H a g I start m) : Mapped t.1 t.2 m := f.mapped h.2.1 h.2.2

/-- The store of a return address is not visible to the caller. -/
theorem pushed (f : GoFrame p H ⟨sp, depth, top⟩ g I start m) (deep : 8 ≤ depth) :
    GoEffect p writerAssert H sp [] 0 m (storeLE 8 m (sp - 8) ret) := by
  have below := f.callee (k := 8) (d := 0) (top := 8) deep (by omega) rfl
  have base : sp - word 8 + word 0 = sp - 8 := BitVec.add_zero _
  have writes : Changes [(sp - word 8 + word 0, 8)] m (storeLE 8 m (sp - 8) ret) := by
    rw [base]
    exact .store (off := 0) (List.mem_singleton_self _) (by decide) (BitVec.add_zero _).symm _ _
  have e : GoEffect p writerAssert H (sp - word 8) [(sp - word 8, 8)] 0 m _ :=
    below.own (l := 0) (n := 8) (Nat.le_refl 8)
      ⟨_, .head _, 0, rfl, Nat.le_refl 8⟩ writes
  exact f.lift (k := 8) deep e fun r one => by
    obtain rfl := List.mem_singleton.mp one
    exact .inl (.refl _)

/-- The frame after the store of a return address by CALL. -/
theorem _root_.BtcLean.Impl.ISA.GoFrame.push
    (f : GoFrame p H ⟨sp, depth, top⟩ g I start m) (deep : 8 ≤ depth) :
    GoFrame p H ⟨sp, depth, top⟩ g I start (storeLE 8 m (sp - 8) ret) :=
  f.after (pushed (ret := ret) f deep) fun _ _ _ mem => by cases mem

/-- A CALL gives the entry of the library function. -/
theorem Enters.enter (h : Enters base ret sp g m u) (f : GoFrame p H ⟨sp, depth, top⟩ g I start m)
    (text : Linked p I start (base, code)) (deep : 8 + d ≤ depth) (fits : slots ≤ 8 + top)
    (canonical : ret.toNat < 2 ^ 47) : GoEnter p H d slots base code I start u := by
  have frame := (f.push (ret := ret) (by omega)).callee (k := 8) (d := d) (top := slots)
    deep fits rfl
  have word : readLE u.mem (u.regs 4) 8 = ret := by
    rw [h.2, h.1.stack]
    exact Scan.read_eight _ _ _
  refine ⟨⟨h.1.pc, rfl, rfl, h.1.low, h.1.high⟩, ?_, by rwa [word], ?_⟩
  · rw [h.2]
    exact text.now frame
  rw [h.1.stack, h.1.thread, h.2]
  exact frame

/-- The caller continues with its own stack pointer at the return address. -/
theorem Enters.back (h : Enters base ret sp g m u) (back : Back u t) : Runs ret sp g t := by
  have word : readLE u.mem (u.regs 4) 8 = ret := by
    rw [h.2, h.1.stack]
    exact Scan.read_eight _ _ _
  unfold Back at back
  rwa [word, h.1.stack, h.1.thread, BitVec.sub_add_cancel] at back

/-- The effect of the function together with the CALL. -/
theorem Enters.effect (h : Enters base ret sp g m u)
    (f : GoFrame p H ⟨sp, depth, top⟩ g I start m) (deep : 8 ≤ depth)
    (e : GoEffect p writerAssert H (u.regs 4) rs cost u.mem heap)
    (cover : ∀ r ∈ rs, Inside r (sp - word 8, 8) ∨ ∃ q ∈ qs, Inside r q) :
    GoEffect p writerAssert H sp qs cost m heap := by
  rw [h.1.stack, h.2] at e
  have first := (pushed (ret := ret) f deep).mono (qs := qs) fun _ mem => by cases mem
  have total := first.trans ((f.push (ret := ret) deep).lift (k := 8) deep e cover)
  rwa [Nat.zero_add] at total

/-- A block that starts at a known counter. -/
theorem from_pc {a : Word} (at_ : s.pc = a)
    (run : CheckedArrives p ⟨a, s.regs, s.flags, s.mem, s.fsBase⟩ post) :
    CheckedArrives p s post := by
  obtain ⟨pc, r, f, m, fs⟩ := s
  obtain rfl : pc = a := at_
  exact run

/-- A checked path keeps linked code in place. -/
theorem mapped_after (h : CheckedTrace p s t) (image : Mapped base code s.mem)
    (ex : UserSpan p.executable base code.size) : Mapped base code t.mem :=
  fun i lt => (h.frame (p.protectedCode _ (ex.2 i lt).2)).trans (image i lt)

/-- A block that ends in a return is a checked path. -/
theorem Returns.arrives (h : Returns p s post) : CheckedArrives p s post := by
  have first := h.pc
  obtain ⟨before, after, path, -, last, ok⟩ := h
  exact ⟨first, after, path.tail last, ok⟩

end BtcLean.Impl.ISA.X86
