import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireGrant
import BtcLean.Impl.ISA.RV64.ExecuteCompactWideCall

/-!
  # The RV64 count caller for outputs

  Checked claims:
  * Halfword counts still use the previously checked entry.
  * The FE arm starts on the same stack and crosses all three thresholds.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {m heap scratch : Memory} {t c a b u v : State}
  {body : TxBody} {i : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}

open BtcLean.Script.Sighash

variable {y z j s w x : State} {h sig : List UInt8} {input : TxIn}
  {signature key : Script.Token} {tx : Tx}

variable {d e f g k : State}

open BtcLean.Impl.ISA.SerializerChannel (buffer)
open BtcLean.Serialize

variable {prior payload : List UInt8} {n extent : Nat} {sp link dst : Word}

/-- Registers, caller extent and count at a call of WriteVarIntBuf
for the selected transaction's outputs or their scripts. -/
structure WireCountEntry (sp link : Word) (n : Nat) (s : State) : Prop where
  /-- This is the linked method. -/
  pc : s.pc = btcdRV64WriteVarIntBufBase
  /-- The actual return link is even. -/
  linkWord : s.regs 1 = link ∧ link &&& ~~~1 = link
  /-- The caller stack and goroutine pointer are live. -/
  caller : s.regs 2 = sp + 40 ∧ s.regs 27 = 0x6000
  /-- The actual writer and receiver occupy the two interface registers. -/
  writer : s.regs 10 = writerPtr ∧ s.regs 11 = hashPtr
  /-- The encoding version is zero, and the count fits in a word. -/
  count : s.regs 12 = 0 ∧ s.regs 13 = word n ∧ n < 2 ^ 32
  /-- The input scratch slice names the original allocation. -/
  bytes : s.regs 14 = buffer ∧ s.regs 15 = 8 ∧ s.regs 16 = 8
  /-- Both guard checks and each argument spill fit inside the caller stack. -/
  room : 0x7000 + 88 ≤ sp.toNat ∧ sp.toNat + 88 ≤ serializerSP.toNat ∧ sp.toNat % 8 = 0

/-- Counts below 65536 satisfy the original short-count calling convention. -/
theorem WireCountEntry.narrow (entry : WireCountEntry sp link n s)
    (small : n < 2 ^ 16) : CompactEntry sp link n s :=
  ⟨entry.pc, entry.linkWord, entry.caller, entry.writer,
    ⟨entry.count.1, entry.count.2.1, small⟩, entry.bytes, entry.room⟩

/-- The larger counts pass the existing stack guard and save the same four
words. The measured unsigned comparisons reach the FE store at +192. -/
theorem WireCountEntry.wide (entry : WireCountEntry sp link n s)
    (ready : WireWriter s.mem prior) (lo : 2 ^ 16 ≤ n) :
    ∃ t, CheckedTrace permissions s t ∧ t.pc = btcdRV64WriteVarIntBufBase + 192 ∧
      t.regs 2 = sp ∧ t.regs 27 = 0x6000 ∧ t.regs 10 = writerPtr ∧
      t.regs 11 = hashPtr ∧ t.regs 13 = word n ∧ t.regs 14 = buffer ∧ t.regs 16 = 8 ∧
      t.mem = compactSaved s.mem sp link writerPtr hashPtr buffer := by
  have image := SigningSerial.compact ready.linked
  obtain ⟨room, hi, aligned⟩ := entry.room
  have fit := hi.trans (by decide : serializerSP.toNat ≤ 0x9000)
  have safe : DisjointRead sp 88 btcdRV64WriteVarIntBufBase btcdRV64WriteVarIntBuf.size :=
    separate (by omega) (by decide +kernel) (.inl (fit.trans (by decide)))
  obtain ⟨base, thread⟩ := entry.caller
  obtain ⟨a, steps, pc, top, g, table, receiver, count, src, len, cap, mem⟩ :=
    compactStart image.1 image.2.1 safe (writable (by omega) fit) aligned base
      (by rw [thread]; exact ⟨by decide, readable (by decide)⟩)
      (by rw [thread, ready.guard, base, BitVec.toNat_add_of_lt (by
            change sp.toNat + 40 < 2 ^ 64
            omega)]
          change 0x7000 < sp.toNat + 40
          omega)
  rw [← entry.pc] at steps
  have value := count.trans entry.count.2.1
  have actual : (a.regs 13).toNat = n := by
    rw [value]
    exact Nat.mod_eq_of_lt (lt_trans entry.count.2.2 (by decide : 2 ^ 32 < 2 ^ 64))
  obtain ⟨t, test, loc, frame, gor, itab, target, word, addr, full, same⟩ :=
    compactWideTest (steps.mapped image.1 image.2.1.2) image.2.1
      (by rw [actual]; exact lo) (by rw [actual]; exact entry.count.2.2)
      (len.trans entry.bytes.2.1)
  rw [← pc] at test
  rw [entry.linkWord.1, entry.writer.1, entry.writer.2, entry.bytes.1] at mem
  exact ⟨t, steps.trans test, loc, frame.trans top, gor.trans (g.trans thread),
    itab.trans (table.trans entry.writer.1), target.trans (receiver.trans entry.writer.2),
    word.trans value, addr.trans (src.trans entry.bytes.1), full.trans (cap.trans entry.bytes.2.2),
    same.trans mem⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
