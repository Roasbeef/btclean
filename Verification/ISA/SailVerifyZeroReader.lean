import SailVerifySequenceText
import BtcLean.Impl.ISA.RV64.EvalZeroReader

/-!
  # Pairing the RV64 interpreter's empty token read with Sail

  The interpreter calls GetScriptOp at its linked displacement and
  receives the original opcode and the cursor past the length field.
  Only the interpreter prefix and the reader authorize instruction
  fetches. The ordinary user RAM assumption covers the original data
  permissions. Neither the script suffix nor the load bias is fixed.

  Checked claims:
  * The checked trace from EvalScript +372 to +400 retires in Sail
    with the same machine states, including the reader's return.
  * The cursor advances by the encoded byte size and the three vector
    pointers stay null. The saved registers and frame reads survive.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.CoreZero

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Eval

set_option maxRecDepth 65536

variable {base data guard : Word} {r : Nat → Word} {m : Memory} {p : Permissions}
  {op : UInt8} {tail rest : List UInt8}

/-- Only the interpreter prefix and its linked reader supply instruction bytes. -/
def ReaderImages (base a : Word) (code : Array (BitVec 8)) : Prop :=
  (a = base ∧ code = body) ∨ (a = base + 0xa50a ∧ code = coreRV64GetOp)

private theorem gap (base : Word) : Gapped (ReaderImages base) := by
  have sep : base.toNat + body.size < (base + 0xa50a).toNat ∨
      (base + 0xa50a).toNat + coreRV64GetOp.size < base.toNat := by
    rw [BitVec.toNat_add]
    change base.toNat + 1408 < (base.toNat + 42250) % 2^64 ∨
      (base.toNat + 42250) % 2^64 + 548 < base.toNat
    omega
  rintro a left b right (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr sep
  · exact .inr sep.symm
  · exact .inl ⟨rfl, rfl⟩

private theorem body_fetches : everyHalfword body 0 704 = true := by
  decide +kernel

/-- Starting at the reader call setup, Sail retires the same steps through
the return with the exact opcode, advanced cursor and empty vector. -/
theorem paired_readZeroLength (ramOK : UserRAM p) (mapped : Text.Mapped base body m)
    (access : Span p.readable (r 2) 1744) (write : Span p.writable (r 2) 1744)
    (aligned : (r 2).toNat % 8 = 0)
    (refs : References m (r 2)) (endAt : EndAt m (r 18) (r 27))
    (size : DataAccess p.readable (r 18 + 28) 4)
    (ptr : DataAccess p.readable (r 18) 8)
    (ex : TextAccess p base body.size)
    (reader : Reader p m base (r 2) guard data (op :: tail).length)
    (view : ScriptRange m data (r 27) (op :: tail))
    (cursor : readLE m (r 2 + 208) 8 = data)
    (script : DisjointRead (r 2) 1744 data (op :: tail).length)
    (safe : DisjointRead (r 2) 1744 guard 8)
    (read : Span p.readable data (op :: tail).length)
    (parse : Script.Token.read op tail = some (⟨op, []⟩, rest))
    (empty : Core.Output.Header m (r 2 + 312) 0 0 0) :
    ∃ t, Relation.ReflTransGen (PairedIn p (ReaderImages base)) ⟨base + 372, r, m⟩ t ∧
      t.pc = base + 400 ∧ GetOp.Restored (put r 1 (base + 400)) t.regs ∧
      (slots (r 2)).Preserved 112 m t.mem ∧ t.regs 10 = 1 ∧
      readLE t.mem (r 2 + 204) 4 = word op.toNat ∧
      readLE t.mem (r 2 + 208) 8 = data + word (Script.Token.mk op []).byteSize ∧
      Output.Header t.mem (r 2 + 312) 0 0 0 := by
  have load : Loaded p (ReaderImages base) m := by
    rintro a code (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨ex, mapped, 704, body_fetches⟩
    · exact ⟨reader.exec, reader.code, CoreSequence.fetches .reader⟩
  have caller : ReaderImages base base body := .inl ⟨rfl, rfl⟩
  have child : ReaderImages base (base + 0xa50a) coreRV64GetOp := .inr ⟨rfl, rfl⟩
  have narrow : Reader (withinImages p (ReaderImages base)) m base (r 2) guard data
      (op :: tail).length :=
    { reader with exec := member_access child reader.exec }
  obtain ⟨t, path, result⟩ := readZeroLength (p := withinImages p (ReaderImages base))
    (r := r) mapped access write aligned refs endAt size ptr (member_access caller ex) narrow
    view cursor script safe read parse empty
  refine ⟨t, paired_segment ramOK (gap base) load path ?_, result⟩
  have even := ex.1
  rw [result.1, BitVec.toNat_add]
  change (base.toNat + 400) % 2^64 % 2 = 0
  omega

set_option linter.hashCommand false in
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreZero.paired_readZeroLength

end BtcLean.Impl.ISA.RV64.SailCheck.CoreZero
