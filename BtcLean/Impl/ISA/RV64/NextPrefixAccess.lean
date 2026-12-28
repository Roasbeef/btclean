import BtcLean.Impl.ISA.RV64.NextFieldAccess

/-!
  # Permission checks for complete PUSHDATA tokens on RV64

  The successful branch checks the computed slice against the capacity
  before publishing the length, capacity and backing pointer.

  Checked claims:
  * With sufficient stack and a disabled barrier, Next returns true on
    every complete length-prefixed push. The payload, cursor and suffix
    agree with the independent parser, including for an empty push.
-/

namespace BtcLean.Impl.ISA.RV64.Next

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 16384

variable {p : Permissions} {r : Nat → Word} {m : Memory} {data : Word} {bytes : List UInt8}
  {pos cap k : Nat} {lt : pos < bytes.length}

private theorem returnPayload (cur : Nat → Word) (m : Memory) (ra sp g : Word)
    (ex : TextAccess p btcdRV64NextBase btcdRV64Next.size)
    (reloadPC : DataAccess p.readable (frame sp) 8)
    (mapped : Text.Mapped btcdRV64NextBase btcdRV64Next m)
    (stack : cur 2 = frame sp) (thread : cur 27 = g)
    (saved : readLE m (frame sp) 8 = ra) (aligned : ra &&& ~~~1 = ra) :
    RunToRet (some p) ⟨btcdRV64NextBase + 886, cur, m⟩ (fun t => t.pc = ra ∧ t.regs 1 = ra ∧
      t.regs 2 = sp ∧ t.regs 27 = g ∧ t.regs 10 = 1 ∧ t.mem = m) := by
  have restored : frame sp + 104 = sp := by
    unfold frame
    rw [BitVec.add_assoc]
    exact BitVec.add_zero sp
  have exec : Need (some p) (fun p => TextAccess p btcdRV64NextBase btcdRV64Next.size) :=
    Need.some.mpr ex
  rv_block mapped
  rw [stack, saved, restored, aligned]
  exact ⟨reloadPC, rfl, rfl, rfl, thread, trivial⟩

private theorem publishPayload (r : Nat → Word) (m : Memory)
    (pos k cap n : Nat) (ra sp : Word)
    (ex : TextAccess p btcdRV64NextBase btcdRV64Next.size)
    (reloadPC : DataAccess p.readable (frame sp) 8)
    (mapped : Text.Mapped btcdRV64NextBase btcdRV64Next m)
    (write : Span p.writable (r 10) 88) (addrAligned : (r 10).toNat % 8 = 0)
    (barrier : DataAccess p.readable btcdRV64Barrier 4)
    (text : DisjointRead (r 10) 88 btcdRV64NextBase btcdRV64Next.size)
    (slot : DisjointRead (r 10) 88 (frame sp) 8) (saved : readLE m (frame sp) 8 = ra)
    (stack : r 2 = frame sp) (aligned : ra &&& ~~~1 = ra)
    (flag : DisjointRead (r 10) 88 btcdRV64Barrier 4)
    (disabled : readLE m btcdRV64Barrier 4 = 0)
    (limit : cap < 2 ^ 63) (short : n < 2 ^ 31) (full : pos + 1 + k + n ≤ cap)
    (cursor : r 6 = word pos) (width : r 19 = -word k)
    (field : r 21 = word n) (space : r 18 = word (cap - (pos + 1 + k))) :
    RunToRet (some p) ⟨btcdRV64NextBase + 796, r, m⟩ (fun t => t.pc = ra ∧ t.regs 1 = ra ∧
      t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 10 = 1 ∧
      t.mem = publishSlice m (r 10) (r 5) (r 9) (pos + 1 + k) n cap) := by
  have addr : btcdRV64NextBase + (808#64 + (0x7d1000 + -712)) = btcdRV64Barrier := by decide
  have read : DisjointRead (r 10 + 28) 4 btcdRV64Barrier 4 := flag.storeField 28 4 (by decide)
  have add : word pos + (word n - -word k + 1) = word (pos + 1 + k + n) := by
    have sum (a b : Nat) : word a + word b = word (a + b) := (BitVec.ofNat_add ..).symm
    rw [BitVec.sub_neg, sum, show word (n + k) + 1 = word (n + k + 1) from
      BitVec.ofNat_add_ofNat (n + k) 1, sum]
    congr 1
    omega
  have exec : Need (some p) (fun p => TextAccess p btcdRV64NextBase btcdRV64Next.size) :=
    Need.some.mpr ex
  rv_block mapped
  rw [cursor, width, field, add]
  refine ⟨Spend.rvSlot write addrAligned (by decide) (by decide) (by decide), ?_⟩
  have updated := mapped_store (off := 28) (n := 4) (v := word (pos + 1 + k + n))
    text (by decide) mapped
  rv_block updated
  rw [addr, read.read_store, disabled, ite_eq_left (by decide)]
  refine ⟨barrier, ?_⟩
  rv_block updated
  refine ⟨Spend.rvSlot write addrAligned (by decide) (by decide) (by decide), ?_⟩
  have published : Text.Mapped btcdRV64NextBase btcdRV64Next
      (setOpcode m (r 10) (r 5) (pos + 1 + k + n)) := mapped_store text (by decide) updated
  rv_block published
  have upper := payload_capacity full limit
  rw [field, extend_small short, space, ite_eq_right
    (fun h => Nat.not_lt.mpr upper (of_decide_eq_true h))]
  rv_block published
  refine ⟨Spend.rvSlot write addrAligned (by decide) (by decide) (by decide), ?_⟩
  have sized := mapped_store (off := 56) (n := 8) (v := word n) text (by decide) published
  rv_block sized
  rw [space]
  refine ⟨Spend.rvSlot write addrAligned (by decide) (by decide) (by decide), ?_⟩
  let op := setOpcode m (r 10) (r 5) (pos + 1 + k + n)
  have lengths : Text.Mapped btcdRV64NextBase btcdRV64Next
      (setLengths op (r 10) n (cap - (pos + 1 + k))) := mapped_store text (by decide) sized
  rv_block lengths
  have second : btcdRV64NextBase + (856#64 + (0x7d1000 + -760)) = btcdRV64Barrier := by decide
  have off : readLE op btcdRV64Barrier 4 = 0 := (read_opcode flag m _ _).trans disabled
  rw [second, read_lengths flag, off, ite_eq_left (by decide)]
  refine ⟨barrier, ?_⟩
  rv_block lengths
  refine ⟨Spend.rvSlot write addrAligned (by decide) (by decide) (by decide), ?_⟩
  apply returnPayload _ _ ra sp (r 27) ex reloadPC
  · exact mapped_store text (by decide) lengths
  · exact stack
  · rfl
  · exact (read_slice slot m (r 5) (r 9) (pos + 1 + k) n cap).trans saved
  · exact aligned

/-- A complete PUSHDATA1, PUSHDATA2 or PUSHDATA4 push returns true
and publishes the exact payload selected by Token.read. The trace checks
every field byte, barrier test, receiver store and stack access. -/
theorem checked_prefixed (h : PushAccess p r m data bytes pos cap lt)
    (pref : Prefix bytes[pos] k) (full : pos + 1 + k + payloadLen m data pos k ≤ bytes.length) :
    let op := bytes[pos]
    let n := payloadLen m data pos k
    let address := payloadBase data pos k cap
    Returns p ⟨btcdRV64NextBase, r, m⟩ (fun t =>
      t.pc = r 1 ∧ t.regs 1 = r 1 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.regs 10 = 1 ∧
      t.mem = publishSlice (spilled r m) (r 10) (record btcdRV64OpcodesBase op)
        address (pos + 1 + k) n cap ∧
      SliceResult m t.mem (r 10) data btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase
        btcdRV64Barrier bytes pos cap (pos + 1 + k) n op address) := by
  dsimp only
  have complete : k ≤ bytes.length - (pos + 1) := by omega
  obtain ⟨⟨pc, mid, heap⟩, loads, dest, mem, ptr, index, remain, base, room, wd, field,
    stack, receiver, g⟩ := checked_length h pref complete
  dsimp only at dest mem ptr index remain base room wd field stack receiver g
  change heap = spilled r m at mem
  change mid 2 = frame (r 2) at stack
  change mid 10 = r 10 at receiver
  change mid 27 = r 27 at g
  change mid 21 = word (payloadLen (spilled r m) data pos k) at field
  subst pc heap
  have ready := h.after
  have ex := h.entry.text
  have image : Text.Mapped btcdRV64NextBase btcdRV64Next (spilled r m) :=
    CheckedTrace.mapped loads h.mapped ex.2
  have fits := h.fits
  have bound := h.bound
  rw [payloadLen_eq h.input.view ready.view complete] at field
  obtain ⟨⟨q, regs, out⟩, checks, branch, memory, keep⟩ :=
    checked_payload mid _ field remain (by omega) (by omega) ex image
  dsimp only at branch memory keep
  subst q out
  have recv := (keep 10 (by decide) (by decide)).trans receiver
  have run := publishPayload regs (spilled r m) pos k cap (payloadLen m data pos k) (r 1) (r 2)
    ex h.entry.link image (recv.symm ▸ h.write) (by rw [recv]; exact h.entry.aligned)
    h.barrier (recv.symm ▸ h.text) (recv.symm ▸ h.link.1.flip) h.saved
    ((keep 2 (by decide) (by decide)).trans stack) h.aligned (recv.symm ▸ h.flag) ready.disabled
    h.limit (by omega) (by omega) ((keep 6 (by decide) (by decide)).trans index)
    ((keep 19 (by decide) (by decide)).trans wd) ((keep 21 (by decide) (by decide)).trans field)
    ((keep 18 (by decide) (by decide)).trans room)
  obtain ⟨before, after, steps, last, step, retPC, saved, rsp, goroutine, ok, written⟩ := run
  rw [recv, keep 5 (by decide) (by decide), ptr, keep 9 (by decide) (by decide), base] at written
  rw [keep 27 (by decide) (by decide), g] at goroutine
  refine ⟨before, after, (loads.trans checks).trans steps, last, step, retPC, saved, rsp,
    goroutine, ok, written, ?_⟩
  rw [written]
  exact slice_result ready h.safe h.flag (spill_ordinal h.spill.1 (advanced_ordinal r m))
    full bound (fun _ => payloadBase_eq (by omega)) (read_payload h.input.view pref full)

end BtcLean.Impl.ISA.RV64.Next
