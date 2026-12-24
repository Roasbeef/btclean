import BtcLean.Impl.ISA.GoGiftFrame
import BtcLean.Impl.ISA.RV64.ExecuteWireDeferBack
import BtcLean.Impl.ISA.RV64.ExecuteWireDeferSend
import BtcLean.Impl.ISA.RV64.ExecuteWireDeferStart
import BtcLean.Impl.ISA.RV64.WireBench
import BtcLean.Impl.ISA.RV64.WireGate
import BtcLean.Impl.ISA.RV64.WirePool

/-!
  # The deferred function of btcd's RV64 serializer

  BtcEncode defers a call that offers its buffer to the pool. The deferred
  function reads the channel and the slice from its closure, which lies in the
  frame of BtcEncode.

  Checked claims:
  * Every run from the entry gives the buffer back and changes no other byte
    that the caller can see.
-/

namespace BtcLean.Impl.ISA.RV64.Wire

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Execute

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {S : Spot} {msg : List UInt8}
  {e top : Nat} {s : State} {ptr : Word}

/-- The code of the deferred function. -/
def deferTexts : List (Word × Array (BitVec 8)) :=
  [(btcdRV64TxEncodeDeferBase, btcdRV64TxEncodeDefer),
    (btcdRV64SelectSendTrampolineBase, btcdRV64SelectSendTrampoline),
    (btcdRV64SelectSendBase, btcdRV64SelectSend)]

/-- The closure of the deferred function at `ptr` holds the channel and the
buffer. -/
def Deferred (ptr chan b : Word) (m : Memory) : Prop :=
  readLE m (ptr + 8) 8 = chan ∧ readLE m (ptr + 16) 8 = b ∧ readLE m (ptr + 24) 8 = 8 ∧
    readLE m (ptr + 32) 8 = 8

/-- The slice header that the deferred function builds. -/
private theorem header (m : Memory) (sp ptr : Word) :
    let out := sendElement m sp ptr
    readLE out sp 8 = readLE m sp 8 ∧ readLE out (sp + 24) 8 = readLE m (ptr + 16) 8 ∧
      readLE out (sp + 32) 8 = readLE m (ptr + 24) 8 ∧
      readLE out (sp + 40) 8 = readLE m (ptr + 32) 8 := by
  dsimp only [sendElement]
  refine ⟨?_, by simp (disch := decide) only [DisjointRead.read_field, Scan.read_eight, and_self]⟩
  have h : ∀ out, out = storeLE 8 (storeLE 8 (storeLE 8 m (sp + 24) (readLE m (ptr + 16) 8))
      (sp + 32) (readLE m (ptr + 24) 8)) (sp + 40) (readLE m (ptr + 32) 8) →
      readLE out (sp + 0) 8 = readLE m (sp + 0) 8 := by
    rintro _ rfl
    simp (disch := decide) only [DisjointRead.read_field]
  have eq := h _ rfl
  rwa [show sp + 0 = sp from BitVec.add_zero _] at eq

private theorem stores (m : Memory) (sp ptr : Word) :
    Changes (zone sp 48 0) m (sendElement m sp ptr) := by
  unfold sendElement
  exact spill _ _ (by decide) _ <| spill _ _ (by decide) _ <| spill _ _ (by decide) _ .refl

/-- Every run from the entry offers the buffer to the pool and returns. The
closure lies `l` bytes above the stack pointer. -/
theorem defer_run {l : Nat} (line : Line p H S top msg s.mem)
    (pc : s.pc = btcdRV64TxEncodeDeferBase) (even : s.regs 1 &&& ~~~1 = s.regs 1)
    (stack : s.regs 2 = S.sp) (thread : s.regs 27 = S.g) (pool : Pool p lib H e)
    (deep : e + 48 ≤ S.depth) (code : ∀ t ∈ deferTexts, Linked p S.I S.start t)
    (cell : Span S.I btcdRV64BinarySerializer 8) (ptr : s.regs 26 = S.sp + word l)
    (place : 8 ≤ l ∧ l % 8 = 0 ∧ l + 40 ≤ top)
    (closure : Deferred (S.sp + word l) (readLE S.start btcdRV64BinarySerializer 8) S.b s.mem)
    (buf : GoOwned p H (S.area top) S.I S.b 8 s.mem) (lined : S.b.toNat % 8 = 0) :
    Served p lib (fun t => t.pc = s.regs 1 ∧ t.regs 2 = S.sp ∧ t.regs 27 = S.g ∧
      GoGift p writerAssert H S.sp S.b 8 [] 0 s.mem t.mem) s := by
  have own := code _ (.head _)
  have jump := code (btcdRV64SelectSendTrampolineBase, btcdRV64SelectSendTrampoline)
    (by simp [deferTexts])
  have target := code (btcdRV64SelectSendBase, btcdRV64SelectSend) (by simp [deferTexts])
  have o := line.opens (k := 48) (n := 0) stack thread own.1 (by omega) (by omega) rfl (by omega)
  have first := wireDeferStart (r := s.regs) (own.now line.frame) own.1 (o.safe 48 (by decide))
    (o.write 48 (by decide)) o.aligned o.top o.guard o.room
  refine Served.block (from_pc pc first) fun t ⟨tpc, t2, t27, t26, tm⟩ => ?_
  have writes : Changes (zone (S.push 48).sp 48 0) s.mem t.mem := by
    rw [tm]
    exact spill _ _ (by decide) _ .refl
  have framed : Scan.Framed s.mem t.mem (S.push 48).sp 48 := by
    rw [tm]
    apply Scan.Framed.write (by decide)
    exact fun _ _ _ => rfl
  have field (off : Nat) (fits : off + 8 ≤ 40) :
      readLE t.mem (S.sp + word l + BitVec.ofNat 64 off) 8 =
        readLE s.mem (S.sp + word l + BitVec.ofNat 64 off) 8 := by
    rw [BitVec.add_assoc, word, ← BitVec.ofNat_add]
    exact framed _ _ (line.far (by omega) (by omega) (by omega))
  have ⟨line', e1⟩ := o.line.stores writes
  have access : Span p.readable (s.regs 26) 40 := by
    rw [ptr]
    exact line.frame.held.high line.frame.held.read place.2.2
  have go := wireDeferSend (r := t.regs) (sp := (S.push 48).sp) (own.now line'.frame) own.1
    (o.safe 48 (by decide)) (o.write 48 (by decide)) o.aligned (jump.now line'.frame) jump.1
    (codeAway (o.write 48 (by decide)) jump.1.2) (by rw [t26]; exact access)
    (by
      have even := line.frame.aligned
      change S.sp.toNat % 8 = 0 at even
      rw [t26, ptr, BitVec.toNat_add, word, BitVec.toNat_ofNat]
      omega) t2
  refine Served.block (from_pc tpc go) fun u ⟨upc, u1, u2, u27, u10, u11, um⟩ => ?_
  obtain ⟨h0, h24, h32, h40⟩ := header t.mem (S.push 48).sp (t.regs 26)
  rw [← um] at h0 h24 h32 h40
  rw [t26, ptr] at u10 h24 h32 h40
  have ⟨line'', e2⟩ := line'.stores (heap := u.mem) (by rw [um]; exact stores _ _ _)
  have all := e1.trans e2
  have deep' : e ≤ (S.push 48).depth := by change e ≤ S.depth - 48; omega
  have elem := line''.part (d := e) (up := 24) (off := 24) (l := 24) deep' le_rfl (by decide)
  have mine : GoOwned p H ((S.push 48).area (48 + 8 + 0)) S.I S.b 8 u.mem :=
    (buf.callee line.frame (k := 48) (d := S.depth - 48) (top := 56)
      (by change 48 + (S.depth - 48) ≤ S.depth; omega) (by change 56 ≤ 48 + top; omega)).after
      all.grown
  have answers := pool.send S.I S.start S.b u
    ⟨upc, target.now line''.frame, by rw [u1]; decide, by
      rw [u2, u27, t27, thread]
      exact line''.frame.enter deep' (by decide : 24 ≤ 56)⟩
    (by
      rw [u10, line''.frame.read cell]
      exact (field 8 (by decide)).trans closure.1)
    (by
      have even := line''.frame.aligned
      change (S.push 48).sp.toNat % 8 = 0 at even
      rw [u11, BitVec.toNat_add]
      change (_ + 24) % 2 ^ 64 % 8 = 0
      omega)
    (by rw [u2, u11]; exact .owned elem)
    (by rw [u11]; exact h24.trans ((field 16 (by decide)).trans closure.2.1))
    (by
      rw [u11, BitVec.add_assoc]
      exact h32.trans ((field 24 (by decide)).trans closure.2.2.1))
    (by
      rw [u11, BitVec.add_assoc]
      exact h40.trans ((field 32 (by decide)).trans closure.2.2.2)) lined
    (by rw [u2]; exact mine.enter line''.frame deep' (by decide : 24 ≤ 56))
  refine answers.run fun v ⟨⟨vpc, v2, v27⟩, gift⟩ => ?_
  rw [u2] at v2 gift
  have frame := line''.frame.given gift mine mine.apart fun x one r mem => by
    obtain rfl := List.mem_singleton.mp mem
    exact line''.frame.spare (l := 8) (n := 16) (by decide : 8 + 16 ≤ 56) x one
  have link : readLE v.mem (S.push 48).sp 8 = s.regs 1 := by
    have kept := gift.read (b := (S.push 48).sp + word 0) (l := 8)
      (line''.frame.slot (by decide : 0 + 8 ≤ 56))
      (mine.frame line''.frame (by decide : 0 + 8 ≤ 56)).flip fun r mem => by
        obtain rfl := List.mem_singleton.mp mem
        exact line''.frame.clear (l := 8) (n := 16) (off := 0) (k := 8) (by decide)
          (by decide : 0 + 8 ≤ 56) (by decide : 8 + 16 ≤ 56)
    rw [show (S.push 48).sp + word 0 = (S.push 48).sp from BitVec.add_zero _] at kept
    rw [kept, h0, tm, show (S.push 48).sp + 0 = (S.push 48).sp from BitVec.add_zero _]
    exact Scan.read_eight _ _ _
  have ret := wireDeferBack (r := v.regs) (s.regs 1) (own.now frame) own.1
    (by
      rw [v2]
      exact ⟨o.aligned, by simpa using (o.read 48 (by decide)).field 0 8 (by decide)⟩)
    (by rw [v2]; exact link) even
  refine Served.block (from_pc (vpc.trans u1) ret) fun q ⟨qpc, q2, q27, qm⟩ => .done ?_
  refine ⟨qpc, by rw [q2, v2]; exact (S.pop 48).symm, by rw [q27, v27, u27, t27, thread], ?_⟩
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
