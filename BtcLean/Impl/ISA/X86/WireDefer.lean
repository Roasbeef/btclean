import BtcLean.Impl.ISA.WireImages
import BtcLean.Impl.ISA.X86.GoGifts
import BtcLean.Impl.ISA.X86.GoInputs
import BtcLean.Impl.ISA.X86.GoNested
import BtcLean.Impl.ISA.X86.GoParts
import BtcLean.Impl.ISA.X86.GoPrologue
import BtcLean.Impl.ISA.X86.WirePool

/-!
  # The deferred functions of btcd's serializer on x86-64

  BtcEncode, WriteVarBytes, WriteTxOut and WriteOutPoint defer a call that
  offers their buffer to the pool. Each deferred function reads the channel and
  the slice from its closure, which lies in the frame of its caller. The four
  functions differ only in the distance to the channel operation.

  Checked claims:
  * Every run from the entry gives the buffer back and changes no other byte
    that the caller can see.
-/

namespace BtcLean.Impl.ISA.X86.Wire

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

namespace Defer

/-- The frame of the routine. It has no arguments. -/
abbrev layout : Layout := ⟨48, 0⟩

/-- The closure at `ptr` holds the channel and the buffer. -/
def Closed (ptr chan b : Word) (m : Memory) : Prop :=
  readLE m (ptr + 8) 8 = chan ∧ readLE m (ptr + 16) 8 = b ∧ readLE m (ptr + 24) 8 = 8 ∧
    readLE m (ptr + 32) 8 = 8

/-- The routine builds the slice header and offers it to the channel. -/
def Sends (base : Word) (code : Array (BitVec 8)) : Prop :=
  ∀ {p : Permissions} {H : GoHeap} {sp g b chan ptr link : Word} {depth : Nat} {I : Word → Prop}
    {start : Memory} {s : State},
    Kept p H layout sp g depth I start s.mem [(48, 8, link)] 0 s.mem →
    Linked p I start (base, code) →
    Canonical p → 8 ≤ depth → Runs base (sp + word 48) g s → s.regs 2 = ptr →
    Source p H ⟨sp, depth, layout.top⟩ s.mem ptr 40 → Closed ptr chan b s.mem →
    CheckedArrives p s fun u => ∃ m,
      Kept p H layout sp g depth I start s.mem
        [(32, 8, 8), (24, 8, 8), (16, 8, b), (48, 8, link)] 0 m ∧
      Enters btcdAMD64SelectSendBase (base + 55) sp g m u ∧ u.regs 0 = chan ∧
      u.regs 3 = sp + word 16

/-- The routine returns after the send. -/
def Leaves (base : Word) (code : Array (BitVec 8)) : Prop :=
  ∀ {p : Permissions} {H : GoHeap} {sp g link : Word} {depth : Nat} {I : Word → Prop}
    {start : Memory} {s : State},
    Kept p H layout sp g depth I start s.mem [(48, 8, link)] 0 s.mem →
    Linked p I start (base, code) →
    Canonical p → link.toNat < 2 ^ 47 → Runs (base + 55) sp g s →
    CheckedArrives p s fun u => Runs link (sp + word 56) g u ∧ u.mem = s.mem

/-- Runs the instructions up to the call. They are the same in each deferred
function. -/
local macro "defer_send" : tactic => `(tactic| (
  intro p H sp g b chan ptr link depth I start s h code user deep run r2 record closed
  obtain ⟨c1, c2, c3, c4⟩ := closed
  have ex := code.1
  have k := h
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_open user code k text run 48 40 [(48, 8, link)]
  have g1 : readLE _ (ptr + 8) 8 = chan := (k.load record 8 8 (by decide)).trans c1
  have g2 : readLE _ (ptr + 16) 8 = b := (k.load record 16 8 (by decide)).trans c2
  have g3 : readLE _ (ptr + 24) 8 = 8 := (k.load record 24 8 (by decide)).trans c3
  have g4 : readLE _ (ptr + 32) 8 = 8 := (k.load record 32 8 (by decide)).trans c4
  have reads (off : Nat) (fits : off + 8 ≤ 40) :
      UserSpan p.readable (ptr + BitVec.ofNat 64 off) 8 := user.read (record.1.field off 8 fits)
  simp only [r2, g1, g2, g3, g4]
  refine ⟨reads 16 (by decide), reads 24 (by decide), reads 32 (by decide), reads 8 (by decide), ?_⟩
  go_put user code k text 16 8 b rfl
  go_step text run []
  go_put user code k text 24 8 8 rfl
  go_step text run []
  go_put user code k text 32 8 8 rfl
  go_step text run []
  exact ⟨k.below user deep, by dsimp only; decide, _, .refl, _, k,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl, rfl⟩))

/-- Runs the instructions after the call. -/
local macro "defer_leave" : tactic => `(tactic| (
  intro p H sp g link depth I start s h code user canonical run
  have ex := code.1
  have k := h
  have text := code.now k.frame
  dsimp only at text ex
  have link' : readLE s.mem (sp + 48#64) 8 = link := k.holds (48, 8, link) (by field_mem)
  refine from_pc run.pc ?_
  go_step text run [link']
  exact ⟨k.get user 40 8 (by decide), k.get user 48 8 (by decide), canonical,
    rfl, rfl, run.thread, run.low, run.high⟩))

/-- The deferred function of BtcEncode calls the channel operation. -/
theorem send_encode : Sends btcdAMD64TxEncodeDeferBase btcdAMD64TxEncodeDefer := by defer_send

/-- The deferred function of BtcEncode returns. -/
theorem leave_encode : Leaves btcdAMD64TxEncodeDeferBase btcdAMD64TxEncodeDefer := by defer_leave

/-- The deferred function of WriteVarBytes calls the channel operation. -/
theorem send_bytes : Sends btcdAMD64WriteVarBytesDeferBase btcdAMD64WriteVarBytesDefer := by
  defer_send

/-- The deferred function of WriteVarBytes returns. -/
theorem leave_bytes : Leaves btcdAMD64WriteVarBytesDeferBase btcdAMD64WriteVarBytesDefer := by
  defer_leave

/-- The deferred function of WriteTxOut calls the channel operation. -/
theorem send_output : Sends btcdAMD64WriteTxOutDeferBase btcdAMD64WriteTxOutDefer := by defer_send

/-- The deferred function of WriteTxOut returns. -/
theorem leave_output : Leaves btcdAMD64WriteTxOutDeferBase btcdAMD64WriteTxOutDefer := by
  defer_leave

/-- The deferred function of WriteOutPoint calls the channel operation. -/
theorem send_outpoint : Sends btcdAMD64WriteOutPointDeferBase btcdAMD64WriteOutPointDefer := by
  defer_send

/-- The deferred function of WriteOutPoint returns. -/
theorem leave_outpoint : Leaves btcdAMD64WriteOutPointDeferBase btcdAMD64WriteOutPointDefer := by
  defer_leave

end Defer

variable {p : Permissions} {lib : Library} {H : GoHeap} {b : Word} {depth d : Nat}
  {I : Word → Prop} {start : Memory} {s : State} {base : Word} {text : Array (BitVec 8)}

/-- Every run from the entry offers the buffer to the pool and returns. -/
theorem defer_run (sends : Defer.Sends base text) (leaves : Defer.Leaves base text)
    (near : (base + 55).toNat < 2 ^ 47) (enter : GoEnter p H depth 8 base text I start s)
    (user : Canonical p) (pool : Pool p lib H d) (deep : 56 + d ≤ depth)
    (code : Linked p I start (base, text))
    (target : Linked p I start (btcdAMD64SelectSendBase, btcdAMD64SelectSend))
    (cell : Span I btcdAMD64BinarySerializer 8)
    (record : Source p H ⟨s.regs 4, depth, 8⟩ s.mem (s.regs 2) 40)
    (closed : Defer.Closed (s.regs 2) (readLE start btcdAMD64BinarySerializer 8) b s.mem)
    (own : GoOwned p H ⟨s.regs 4, depth, 8⟩ I b 8 s.mem) :
    Served p lib (fun t => Back s t ∧ GoGift p writerAssert H (s.regs 4) b 8 [] 0 s.mem t.mem)
      s := by
  have some' : 8 ≤ 8 + d := by omega
  have top : s.regs 4 - word 48 + word 48 = s.regs 4 := BitVec.sub_add_cancel _ _
  have k := Kept.opening (L := Defer.layout) (d := 8 + d) enter
    (show 48 + (8 + d) ≤ depth by omega) (by decide)
  have record := record.callee (k := 48) (d := 8 + d) (top := Defer.layout.top) enter.frame.held
    (show 48 + (8 + d) ≤ depth by omega) (show 56 ≤ 48 + 8 by decide)
  have own := own.callee (k := 48) (d := 8 + d) (top := Defer.layout.top) enter.frame
    (show 48 + (8 + d) ≤ depth by omega) (show 56 ≤ 48 + 8 by decide)
  refine Served.block (sends k code user some' (by rw [top]; exact enter.run) rfl record
    closed) fun t ⟨m, h, at_, t0, t3⟩ => ?_
  have inner := h.entered at_ some'
  have even : (s.regs 4 - word 48).toNat % 8 = 0 := h.frame.aligned
  have field (q) (mem) := inner.holds q mem
  have own := own.after h.effect.grown
  refine (pool.send I start b t (at_.enter h.frame target le_rfl (by decide) near)
    (t0.trans (inner.frame.read cell).symm) ?_
    (by rw [t3]; exact inner.lot at_ le_rfl (by decide) (by decide))
    (by rw [t3]; exact field (16, 8, b) (by field_mem))
    (by rw [t3, BitVec.add_assoc]; exact field (24, 8, 8) (by field_mem))
    (by rw [t3, BitVec.add_assoc]; exact field (32, 8, 8) (by field_mem))
    (at_.owned h.frame le_rfl (by decide) own)).run fun u ⟨back, gift⟩ => ?_
  · rw [t3, BitVec.toNat_add]
    change ((s.regs 4 - word 48).toNat + 16) % 2 ^ 64 % 8 = 0
    omega
  have gift := at_.gift h.frame some' gift (qs := [(s.regs 4 - word 48, 16)]) fun r mem => by
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨_, .head _, by rw [at_.up]; exact .refl _⟩
  have last := (h.forget (l' := [(48, 8, _)]) (by
    refine List.forall_mem_cons.mpr ⟨by field_mem, List.forall_mem_nil _⟩)).gifted gift own
    (of_decide_eq_true rfl) (by decide)
  refine Served.block (leaves last code user enter.canonical (at_.back back))
    fun v ⟨run, vm⟩ => .done ⟨?_, ?_⟩
  · rw [show s.regs 4 - word 48 + word 56 = s.regs 4 + 8 by
      rw [show word 56 = word 48 + 8 from rfl, ← BitVec.add_assoc, top]] at run
    exact run
  rw [vm]
  refine (enter.gave (L := Defer.layout) (.after h.effect (gift.mono fun r mem => ?_))
    (by change 48 ≤ depth; omega)).wider le_rfl fun x _ _ r mem => ?_
  · obtain rfl := List.mem_singleton.mp mem
    exact ⟨_, .head _, 0, (BitVec.add_zero _).symm, show 0 + 16 ≤ 48 by decide⟩
  obtain rfl := List.mem_singleton.mp mem
  exact Nat.zero_le _

end BtcLean.Impl.ISA.X86.Wire
