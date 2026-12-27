import BtcLean.Impl.ISA.GoGiftFrame
import BtcLean.Impl.ISA.RV64.WireGate
import BtcLean.Impl.ISA.RV64.WireHeld
import BtcLean.Impl.ISA.RV64.WirePool
import BtcLean.Impl.ISA.Spend.Entry
import BtcLean.Impl.ISA.WireImages

/-!
  # The deferred functions of btcd's serializer on RV64

  BtcEncode, WriteVarBytes, WriteTxOut and WriteOutPoint defer a call that offers
  their buffer to the pool. Each deferred function reads the channel and the slice
  from its closure, which lies in the frame of its caller. The three functions
  differ only in the distances of two jumps.

  Checked claims:
  * Every run from the entry gives the buffer back and changes no other byte
    that the caller can see.
-/

namespace BtcLean.Impl.ISA.RV64.Wire

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.RV64.Method (Runs Enters Layout)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- The code that the deferred functions share. -/
def deferTexts : List (Word × Array (BitVec 8)) :=
  [(btcdRV64TxEncodeDeferBase, btcdRV64TxEncodeDefer),
    (btcdRV64SelectSendTrampolineBase, btcdRV64SelectSendTrampoline),
    (btcdRV64SelectSendBase, btcdRV64SelectSend)]

/-- The closure of the deferred function at `ptr` holds the channel and the
buffer. -/
def Deferred (ptr chan b : Word) (m : Memory) : Prop :=
  readLE m (ptr + 8) 8 = chan ∧ readLE m (ptr + 16) 8 = b ∧ readLE m (ptr + 24) 8 = 8 ∧
    readLE m (ptr + 32) 8 = 8

namespace Defer

/-- The frame of the routine. It has no arguments. -/
abbrev layout : Layout := ⟨48, 0⟩

/-- The routine builds the slice header and offers it to the channel. -/
def Sends (base : Word) (code : Array (BitVec 8)) : Prop :=
  ∀ {p : Permissions} {H : GoHeap} {S : Spot} {link ptr chan b : Word} {s : State},
    Held p H layout S s.mem [] s.mem → Linked p S.I S.start (base, code) →
    Linked p S.I S.start (btcdRV64SelectSendTrampolineBase, btcdRV64SelectSendTrampoline) →
    Runs base (S.sp + word 48) S.g s → s.regs 1 = link → s.regs 26 = ptr →
    Source p H (S.area layout.top) s.mem ptr 40 → ptr.toNat % 8 = 0 →
    Deferred ptr chan b s.mem →
    CheckedArrives p s fun u => ∃ m,
      Held p H layout S s.mem [(40, 8, 8), (32, 8, 8), (24, 8, b), (0, 8, link)] m ∧
      Enters btcdRV64SelectSendBase (base + 52) S.sp S.g m u ∧ u.regs 10 = chan ∧
      u.regs 11 = S.sp + word 24

/-- The routine returns after the send. -/
def Leaves (base : Word) (code : Array (BitVec 8)) : Prop :=
  ∀ {p : Permissions} {H : GoHeap} {S : Spot} {link : Word} {s : State},
    Held p H layout S s.mem [(0, 8, link)] s.mem → Linked p S.I S.start (base, code) →
    link &&& ~~~1 = link → Runs (base + 52) S.sp S.g s →
    CheckedArrives p s fun u => Runs link (S.sp + word 48) S.g u ∧ u.mem = s.mem

/-- Runs the instructions up to the call. They are the same in each deferred
function. -/
local macro "defer_send" : tactic => `(tactic| (
  intro p H S link ptr chan b s h code jump run back r26 record even closed
  obtain ⟨c1, c2, c3, c4⟩ := closed
  have ex := code.1
  have hop := jump.1
  have k := h
  have text := k.now code
  dsimp only at text ex hop
  refine from_pc run.pc ?_
  wire_open code k text run 48 48 back
  have g1 : readLE _ (ptr + 8) 8 = chan := (k.load record 8 8 (by decide)).trans c1
  have g2 : readLE _ (ptr + 16) 8 = b := (k.load record 16 8 (by decide)).trans c2
  have g3 : readLE _ (ptr + 24) 8 = 8 := (k.load record 24 8 (by decide)).trans c3
  have g4 : readLE _ (ptr + 32) 8 = 8 := (k.load record 32 8 (by decide)).trans c4
  have reads (off : Word) (fits : off.toNat + 8 ≤ 40) (slot : off.toNat % 8 = 0) :
      DataAccess p.readable (ptr + off) 8 :=
    Spend.rvSlot record.1 even fits (.inr (.inr rfl)) slot
  rv_step text run [r26, g1, g2, g3, g4]
  refine ⟨reads 16 (by decide) (by decide), reads 24 (by decide) (by decide),
    reads 32 (by decide) (by decide), reads 8 (by decide) (by decide), ?_⟩
  wire_put code k text 24 b rfl
  rv_step text run []
  wire_put code k text 32 8 rfl
  rv_step text run []
  wire_put code k text 40 8 rfl
  rv_step text run []
  have stub := k.now jump
  dsimp only at stub
  rv_step stub run []
  exact ⟨_, .refl, _, k, ⟨⟨by dsimp only; decide, rfl, run.thread⟩, rfl, rfl⟩, rfl, rfl⟩))

/-- Runs the instructions after the call. -/
local macro "defer_leave" : tactic => `(tactic| (
  intro p H S link s h code even run
  have ex := code.1
  have text := h.now code
  dsimp only at text ex
  have ⟨back, read⟩ := h.kept.saved (link := link) (by field_mem)
  refine from_pc run.pc ?_
  rv_step text run [back, even]
  exact ⟨read, ⟨rfl, rfl, run.thread⟩, trivial⟩))

/-- The deferred function of BtcEncode calls the channel operation. -/
theorem send_encode : Sends btcdRV64TxEncodeDeferBase btcdRV64TxEncodeDefer := by
  defer_send

/-- The deferred function of BtcEncode returns. -/
theorem leave_encode : Leaves btcdRV64TxEncodeDeferBase btcdRV64TxEncodeDefer := by defer_leave

/-- The deferred function of WriteVarBytes calls the channel operation. -/
theorem send_bytes : Sends btcdRV64WriteVarBytesDeferBase btcdRV64WriteVarBytesDefer := by
  defer_send

/-- The deferred function of WriteVarBytes returns. -/
theorem leave_bytes : Leaves btcdRV64WriteVarBytesDeferBase btcdRV64WriteVarBytesDefer := by
  defer_leave

/-- The deferred function of WriteTxOut calls the channel operation. -/
theorem send_output : Sends btcdRV64WriteTxOutDeferBase btcdRV64WriteTxOutDefer := by
  defer_send

/-- The deferred function of WriteTxOut returns. -/
theorem leave_output : Leaves btcdRV64WriteTxOutDeferBase btcdRV64WriteTxOutDefer := by
  defer_leave

/-- The deferred function of WriteOutPoint calls the channel operation. -/
theorem send_outpoint : Sends btcdRV64WriteOutPointDeferBase btcdRV64WriteOutPointDefer := by
  defer_send

/-- The deferred function of WriteOutPoint returns. -/
theorem leave_outpoint : Leaves btcdRV64WriteOutPointDeferBase btcdRV64WriteOutPointDefer := by
  defer_leave

end Defer

variable {p : Permissions} {lib : Library} {H : GoHeap} {S : Spot} {msg : List UInt8}
  {e top l : Nat} {s : State} {base : Word} {text : Array (BitVec 8)}

/-- Every run from the entry offers the buffer to the pool and returns. The
closure lies `l` bytes above the stack pointer. -/
theorem defer_run (sends : Defer.Sends base text) (leaves : Defer.Leaves base text)
    (site : base + 52 &&& ~~~1 = base + 52) (line : Line p H S top msg s.mem)
    (pc : s.pc = base) (even : s.regs 1 &&& ~~~1 = s.regs 1)
    (stack : s.regs 2 = S.sp) (thread : s.regs 27 = S.g) (pool : Pool p lib H e)
    (deep : e + 48 ≤ S.depth) (own : Linked p S.I S.start (base, text))
    (code : ∀ t ∈ deferTexts, Linked p S.I S.start t)
    (cell : Span S.I btcdRV64BinarySerializer 8) (ptr : s.regs 26 = S.sp + word l)
    (place : 8 ≤ l ∧ l % 8 = 0 ∧ l + 40 ≤ top)
    (closure : Deferred (S.sp + word l) (readLE S.start btcdRV64BinarySerializer 8) S.b s.mem)
    (buf : GoOwned p H (S.area top) S.I S.b 8 s.mem) (lined : S.b.toNat % 8 = 0) :
    Served p lib (fun t => t.pc = s.regs 1 ∧ t.regs 2 = S.sp ∧ t.regs 27 = S.g ∧
      GoGift p writerAssert H S.sp S.b 8 [] 0 s.mem t.mem) s := by
  have jump := code (btcdRV64SelectSendTrampolineBase, btcdRV64SelectSendTrampoline)
    (by simp [deferTexts])
  have target := code (btcdRV64SelectSendBase, btcdRV64SelectSend) (by simp [deferTexts])
  have low : Line p H (S.push 48) 56 msg s.mem := line.push (by omega) rfl (by omega)
  have even' := line.frame.aligned
  change S.sp.toNat % 8 = 0 at even'
  have deep' : e ≤ (S.push 48).depth := by change e ≤ S.depth - 48; omega
  have whole : 48 + (S.depth - 48) ≤ S.depth := by omega
  have record : Source p H ((S.push 48).area 56) s.mem (S.sp + word l) 40 :=
    (Source.owned (line.part (d := S.depth) (up := 8) le_rfl place.1 place.2.2)).callee
      (k := 48) (d := S.depth - 48) (top := 56) (line.less (by omega)).frame.held whole
      (show 56 ≤ 48 + 8 by decide)
  have mine : GoOwned p H ((S.push 48).area 56) S.I S.b 8 s.mem :=
    buf.callee line.frame (k := 48) (d := S.depth - 48) (top := 56) whole
      (by change 56 ≤ 48 + top; omega)
  refine Served.block (sends (S := S.push 48) (low.held (L := Defer.layout)) own jump
    ⟨pc, stack.trans (S.pop 48), thread⟩ rfl ptr record
    (by rw [BitVec.toNat_add, word, BitVec.toNat_ofNat]; omega) closure)
    fun t ⟨m, k, at_, t10, t11⟩ => ?_
  have ⟨line', all, _⟩ := low.stores (S := S.push 48) (k := 48) (n := 0) k.writes
  have mine := mine.after all.grown
  have field (q) (mem) := k.kept.holds q mem
  have elem := line'.part (d := e) (up := 24) (off := 24) (l := 24) deep' le_rfl (by decide)
  refine (pool.send S.I S.start S.b t (at_.enter line'.frame target deep' (by decide) site)
    (by rw [t10, at_.mem, line'.frame.read cell]; rfl) ?_
    (by rw [at_.run.stack, at_.mem, t11]; exact .owned elem)
    (by rw [t11, at_.mem]; exact field (24, 8, S.b) (by field_mem))
    (by rw [t11, at_.mem, BitVec.add_assoc]; exact field (32, 8, 8) (by field_mem))
    (by rw [t11, at_.mem, BitVec.add_assoc]; exact field (40, 8, 8) (by field_mem)) lined
    (by
      rw [at_.run.stack, at_.mem]
      exact mine.enter line'.frame deep' (show 24 ≤ 56 by decide))).run fun v ⟨back, gift⟩ => ?_
  · have even := line'.frame.aligned
    change (S.push 48).sp.toNat % 8 = 0 at even
    rw [t11, BitVec.toNat_add]
    change (_ + 24) % 2 ^ 64 % 8 = 0
    omega
  rw [at_.run.stack, at_.mem] at gift
  have low8 : 0 + 8 ≤ 56 := by decide
  have low24 : 8 + 16 ≤ 56 := by decide
  have frame := line'.frame.given gift mine mine.apart fun x one r mem => by
    obtain rfl := List.mem_singleton.mp mem
    exact line'.frame.spare (l := 8) (n := 16) low24 x one
  have link : readLE v.mem ((S.push 48).sp + word 0) 8 = s.regs 1 :=
    (gift.read (line'.frame.slot (off := 0) (k := 8) low8)
      (mine.frame line'.frame (off := 0) (l := 8) low8).flip fun r mem => by
        obtain rfl := List.mem_singleton.mp mem
        exact line'.frame.clear (l := 8) (n := 16) (.inr (Nat.le_refl 8)) low8 low24).trans
      (field (0, 8, _) (by field_mem))
  refine Served.block (leaves (S := S.push 48) ⟨⟨frame, .refl, List.forall_mem_singleton.mpr link,
    List.forall_mem_singleton.mpr low8⟩, fun _ _ => rfl⟩ own even (at_.back back))
    fun q ⟨run, qm⟩ => .done ⟨run.pc, run.stack.trans (S.pop 48).symm, run.thread, ?_⟩
  rw [qm]
  refine line.frame.liftGift (k := 48) (by change 48 ≤ S.depth; omega) ?_
  refine .after (all.wider le_rfl fun x _ off r mem => ?_) (gift.mono fun r mem => ?_)
  · simp only [zone, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact off _ (.head _)
    exact Nat.zero_le _
  obtain rfl := List.mem_singleton.mp mem
  exact ⟨_, .head _, 8, rfl, by dsimp only; decide⟩

end BtcLean.Impl.ISA.RV64.Wire
