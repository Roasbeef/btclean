import BtcLean.Impl.ISA.RV64.VerifyKeyHashNullInspect
import BtcLean.Impl.ISA.RV64.VerifyKeyHashCheckerRetest

/-!
  # The public key copy with a null signature on RV64

  The checked shape test selects a 33- or 65-byte copy. The stub
  uses the exact key allocation and the existing concrete response.
  The first vector remains a separate null header.

  Checked claims:
  * The linked key copy reaches its tag retest with all original bytes.
  * The temporary writes preserve the caller's slots and locking program.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open Verify (child)
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open VerifySequenceFixture (live kept access imageIndex executable)
open Core.SequencePool (reader)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {hash key : List UInt8} {address array bits : Word}
  {r q : Nat → Word} {m heap : Memory} {s t u v w b y z out : State}

open VerifySequencePool (move)
open BtcLean.Script (Flags)

variable {flags : Flags}
variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The checker has copied the original key at the measured length
and retained the signature header and all saved registers. -/
structure NullCopied (hash key : List UInt8) (address : Word) (t w out : State) : Prop where
  /-- Only the existing linked copy service separates these checked blocks. -/
  path : ∃ u, CheckedTrace permissions w u ∧ u.pc = coreRV64MemcpyPLTBase ∧
    KeyTransfer address key.length u out
  /-- Execution resumes at the key tag retest. -/
  pc : out.pc = coreRV64CheckECDSASignatureBase + 162
  /-- The input arguments and checked key destination remain live. -/
  held : CheckerHeld w.regs out.regs
  /-- The checker guard and saved words remain intact. -/
  saved : CheckerSaved w.regs out.mem
  /-- The original helper registers and locking script are available. -/
  memory : NullMemory hash t out.mem
  /-- The local key bytes agree with the key from the second slot. -/
  bytes : Core.ScriptRange out.mem checkedKey (checkedKey + word key.length) key

/-- A key of a supported shape takes the actual copy path to the tag
retest while the first vector's two null pointers remain intact. -/
theorem NullChecker.copyKey (h : NullChecker flags hash array t w)
    (source : NullSigCall hash key address array s t (Bip66.argument flags))
    (size : hash.length = 20) (good : Spend.HasKeyShape key) :
    ∃ out, NullCopied hash key address t w out := by
  have len := keyCopyLength good
  have bound : key.length ≤ 65 := by omega
  obtain ⟨tag, rest, rfl⟩ : ∃ tag rest, key = tag :: rest := by
    cases key with
    | nil => simp at len
    | cons tag rest => exact ⟨tag, rest, rfl⟩
  obtain ⟨a, start, pc, liveAt, args, saved, inputs⟩ := h.inspect source size (by omega)
  obtain ⟨src, count, obj, sig, code, ver⟩ := args good
  rw [ite_eq_left (show (tag :: rest).length = Spend.keySize tag from good)] at pc
  obtain ⟨u, path, entry, link, dst, lo, n, hold, same⟩ :=
    checkerCopyCall (start.mapped h.mapped h.access.2) h.access liveAt src count obj sig code ver
  rw [← pc] at path
  obtain ⟨call, stub, atCopy, mem, keptRegs⟩ := (inputs.image.trace path).memcpy size u.regs
  rw [← entry] at stub
  have ra := (keptRegs 1 (by decide) (by decide)).trans link
  have top := (keptRegs 2 (by decide) (by decide)).trans hold.1.1
  have dest := (keptRegs 10 (by decide) (by decide)).trans dst
  have addr := (keptRegs 11 (by decide) (by decide)).trans lo
  have bytes := (keptRegs 12 (by decide) (by decide)).trans n
  have copy := movePrefix call bytes (by omega)
  rw [dest, addr, mem] at copy
  have input := source.keyInput inputs.frame (by simp) (by omega)
  have startAddr : checkedKey.toNat = 29904 := rfl
  have transfer : KeyTransfer address (tag :: rest).length u (move call) :=
    ⟨call, stub, atCopy, ra, top, by decide, dest, addr, bytes, len, input.read,
      VerifySequenceFixture.writable (by omega) (by omega),
      input.apart _ _ (kept (by omega)), keyCopyReply atCopy ra top dest bytes len, rfl, copy⟩
  rw [same] at copy
  have writes : Framed a.mem (move call).mem deleteFrame 224 :=
    fun _ _ gap => copy.1 _ _ (gap.storeField 64 _ (by omega))
  refine ⟨move call, ⟨u, start.trans path, entry, transfer⟩, ra, hold.stub keptRegs,
    saved.afterKey copy.1 bound, inputs.after (checkerInside writes), ?_⟩
  refine ⟨?_, input.source.bound, ?_⟩
  · rw [BitVec.toNat_add, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  intro i hi
  rw [copy.2 i hi, input.source.contents i hi]

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
