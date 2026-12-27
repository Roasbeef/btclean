import BtcLean.Impl.ISA.MultisigTurn
import BtcLean.Impl.ISA.X86.MultisigWalk

/-!
  # The walk of btcd's opcodeCheckMultiSig has loaded a pair on x86-64

  At the head of the walk the opcode loads the next key and the address of the
  record of the next signature. An empty signature takes a short way.

  Checked claims:
  * From the head of the walk every run reaches one of the two places with the
    slices of the pair in registers.
-/

namespace BtcLean.Impl.ISA.X86.Multisig

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Multisig (Call Item Turn)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.SigParse (Cursor)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The state after the walk has loaded a pair. -/
structure Loaded (p : Permissions) (H : GoHeap) (I : Word → Prop) (sp : Word) (depth : Nat)
    (c : Call) (flags : Script.Flags) (start first : Memory) (t : Taken) (cost i j : Nat)
    (rec : Word) (key sig : Item) (s : State) : Prop where
  /-- The place depends on the length of the signature. -/
  run : Runs (if sig.bytes.length = 0 then here + 3518 else here + 2377) sp c.thread s
  /-- The tables and the counters. -/
  counters : Counters c t i (c.keys.length - j) s.regs
  /-- The number of used keys, with this one not counted. -/
  used : s.regs 7 = word j
  /-- The record of the signature. -/
  record : s.regs 2 = rec
  /-- The length of the signature. -/
  size : s.regs 9 = word sig.bytes.length
  /-- The slice of the key. -/
  key : s.regs 10 = key.ptr ∧ s.regs 0 = word key.bytes.length ∧ s.regs 6 = word key.cap
  /-- The memory. -/
  memory : Walked p H I sp depth c flags start first t cost (passWords c t i j) s.mem

variable {p : Permissions} {H : GoHeap} {I : Word → Prop} {C : Word → Prop} {sp rec : Word}
  {depth : Nat} {c : Call} {cur : Cursor} {index i j cost : Nat} {flags : Script.Flags}
  {script : List UInt8} {start first : Memory} {t : Taken} {key sig : Item} {s : State}

/-- From the head of the walk to the loaded pair. -/
theorem Head.load (at_ : Head p H I sp depth c flags start first t cost i j s)
    (env : Env p I c cur index flags script start C)
    (code : Linked p I start (here, btcdAMD64OpCheckMultiSig)) (user : Canonical p)
    (turn : Turn c t.recs i j rec key sig) :
    CheckedArrives p s (Loaded p H I sp depth c flags start first t cost i j rec key sig) := by
  obtain ⟨run, regs, h, -⟩ := at_
  have one := turn.first
  have two := turn.second
  have mem := List.mem_of_getElem? turn.record
  have cell := h.tables.sigBlock.own.read.field (8 * i) 8 (h.tables.cell turn.record)
  refine arrives_bind (stepWalk h.paused.begin code user run regs one two turn.enough env.counts
    ⟨user.read cell, h.tables.cells i rec turn.record⟩) fun u ⟨⟨run, regs, u7, u6, u2⟩, k⟩ => ?_
  have h := h.finish k
  have block := h.tables.blocks rec mem
  have row := h.tables.keyBlock.own.read.field (24 * j) 24 (by omega)
  have small := (env.items sig (by
    have := turn.sig_mem
    simp [Call.items, this])).2.2.1
  refine arrives_mono (loadPair h.paused.stage.kept code run u2 u6 regs.keys
    (by simpa using user.read (block.own.read.field 0 24 (by decide)))
    (h.tables.held i rec sig turn.record turn.sig).slice (by omega) (user.read row)
    (h.tables.rows j key two turn.key)) fun v ⟨run, same, v9, slice, eq⟩ => ?_
  exact {
    run := run
    counters := ⟨(same 1 (by decide)).trans regs.left, (same 8 (by decide)).trans regs.more,
      (same 3 (by decide)).trans regs.index, (same 11 (by decide)).trans regs.count,
      (same 12 (by decide)).trans regs.sigs, (same 13 (by decide)).trans regs.total,
      (same 15 (by decide)).trans regs.keys⟩
    used := (same 7 (by decide)).trans u7
    record := (same 2 (by decide)).trans u2
    size := v9
    key := slice
    memory := eq ▸ h }

end BtcLean.Impl.ISA.X86.Multisig
