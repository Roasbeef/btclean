import BtcLean.Impl.ISA.RV64.MultisigPassed

/-!
  # The walk of btcd's RV64 opcodeCheckMultiSig has loaded a pair

  At the head of the walk the opcode loads the next key and the address of the
  record of the next signature. An empty signature takes a short way.

  Checked claims:
  * From the head of the walk every run reaches one of the two places with the
    slices of the pair in registers.
-/

namespace BtcLean.Impl.ISA.RV64.Multisig

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Multisig (Item Call Turn)
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The state after the walk has loaded a pair. -/
structure Loaded (p : Permissions) (H : GoHeap) (I : Word → Prop) (sp : Word) (depth : Nat)
    (c : Call) (flags : Script.Flags) (start : Memory) (keys sigs : Word) (recs : List Word)
    (src : Word) (cap : Nat) (code : List UInt8) (cost i j : Nat) (rec : Word) (key sig : Item)
    (s : State) : Prop where
  /-- The place depends on the length of the signature. -/
  pc : s.pc = if sig.bytes = [] then btcdRV64OpCheckMultiSigBase + 2274 else
    btcdRV64OpCheckMultiSigBase + 1638
  /-- The goroutine. -/
  thread : s.regs 27 = c.thread
  /-- The registers of the walk. -/
  walking : Walking sp c.vm src (word code.length) (word cap) keys sigs (word c.keys.length)
    (word c.sigs.length) (word i) (word (c.sigs.length - i)) (word (c.keys.length - j)) s.regs
  /-- The key. -/
  key : s.regs 22 = key.ptr ∧ s.regs 23 = word key.bytes.length ∧ s.regs 13 = word key.cap
  /-- The record of the signature. -/
  record : s.regs 19 = rec
  /-- The number of used keys, with this one. -/
  used : s.regs 20 = word j
  /-- The length of the signature. -/
  size : s.regs 21 = word sig.bytes.length
  /-- The memory. -/
  memory : Walked p H I sp depth c flags start keys sigs recs src cap code cost
    (passWords c keys sigs src cap code.length i j) s.mem

variable {p : Permissions} {H : GoHeap} {S V : Service} {I : Word → Prop}
  {sp keys sigs src rec : Word} {depth cap : Nat} {c : Call} {cur : SigParse.Cursor}
  {index e cost i j : Nat} {flags : Script.Flags} {script code : List UInt8}
  {start : Memory} {recs : List Word} {key sig : Item} {s : State}

/-- From the head of the walk to the loaded pair. -/
theorem Head.load (at_ : Head p H I sp depth c flags start keys sigs recs src cap code cost i j s)
    (env : Env p S V I c cur index flags script start)
    (frame : Frame H S V e ⟨sp, depth, 648⟩ c cur script) (turn : Turn c recs i j rec key sig) :
    CheckedArrives p s
      (Loaded p H I sp depth c flags start keys sigs recs src cap code cost i j rec key sig) := by
  obtain ⟨pc, thread, walk, used, h, -⟩ := at_
  obtain ⟨_, r, m⟩ := s
  dsimp only at pc thread walk used h
  subst pc
  have first := turn.first
  have second := turn.second
  have enough := turn.enough
  have few := frame.counts
  have t := h.tables
  have less : word (c.keys.length - j + 1) + -1 = word (c.keys.length - j) := word_pred _
  have keyFits : 24 * j + 24 ≤ 24 * c.keys.length := by omega
  have cellFits := t.cell turn.record
  have mem := List.mem_of_getElem? turn.record
  have row := t.rows j key second turn.key
  have rowSpan := t.keyBlock.own.read.field (24 * j) 24 keyFits
  have rowAlign : (keys + word (24 * j)).toNat % 8 = 0 := by
    have := t.keyBlock.align
    rw [BitVec.toNat_add, word, BitVec.toNat_ofNat]
    omega
  have cell : DataAccess p.readable (sigs + word (8 * i)) 8 := by
    refine ⟨?_, t.sigBlock.own.read.field (8 * i) 8 cellFits⟩
    have := t.sigBlock.align
    rw [BitVec.toNat_add, word, BitVec.toNat_ofNat]
    omega
  have held := t.held i rec sig turn.record turn.sig
  have block := t.blocks rec mem
  have caps := (env.items sig (List.mem_cons_of_mem _
    (List.mem_append_left _ turn.sig_mem))).2.2
  obtain ⟨u, path, pc1, g1, walk1, u13, u19, u20, u21, u22, u23, mem1⟩ := walkLoad (r := r)
    (row := keys + word (24 * j)) (slot := sigs + word (8 * i)) (rec := rec)
    (env.seat h.paused.frame frame) walk used
    (by rw [word_int (by omega)]; omega)
    (by rw [less, word_int (by omega), word_int (by omega)]; omega)
    (by rw [word_nat (by omega), word_nat (by omega)]; exact first)
    (by rw [word_nat (by omega), word_nat (by omega)]; exact second)
    (by
      rw [show word (24 * j) = word j * 24 by rw [word, word, Nat.mul_comm, BitVec.ofNat_mul]; rfl,
        ← used]
      ring)
    (by
      rw [show word (8 * i) = word i * 8 by rw [word, word, Nat.mul_comm, BitVec.ofNat_mul]; rfl]
      generalize word i = v
      bv_decide)
    rowSpan rowAlign ((t.keyBlock.below h.paused.lower).flip.field (24 * j) 24 keyFits)
    (by simpa using row.1) row.2.1 row.2.2 cell
    ((t.sigBlock.below h.paused.lower).flip.field (8 * i) 8 cellFits)
    (t.cells i rec turn.record) block.own.read block.align (t.away rec mem).flip held.slice.2.1
  rw [less] at walk1 mem1
  have next := h.puts (q := passWords c keys sigs src cap code.length i j) frame mem1 rfl rfl
  refine ⟨u, path, ?_, g1.trans thread, walk1, ⟨u22, u23, u13⟩, u19, u20, u21, next⟩
  rw [pc1]
  refine ite_congr (propext ⟨fun zero => ?_, fun none => ?_⟩) (fun _ => rfl) fun _ => rfl
  · have := congrArg BitVec.toNat zero
    rw [word_nat (by omega)] at this
    exact List.eq_nil_of_length_eq_zero this
  rw [none]
  rfl

end BtcLean.Impl.ISA.RV64.Multisig
