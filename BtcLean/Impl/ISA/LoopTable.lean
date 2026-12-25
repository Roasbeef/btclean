import BtcLean.Impl.ISA.RV64.Call
import BtcLean.Impl.ISA.TokenizerTables

/-!
  # The opcode table of btcd as an input of the loop

  Step hands a pointer to one of 256 records to the functions below it. A
  record starts with the opcode byte. The number of bytes of the opcode with
  its pushed bytes is at offset 24.

  Checked claims:
  * The table stays valid if its bytes keep their values.
-/

namespace BtcLean.Impl.ISA.Loop

open BtcLean.Impl.Btcd.RiscV (OpcodeTable.width Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Tokenizer (record)

/-- The table is loaded at `base`, and its bytes are inputs. -/
structure OpTable (p : Permissions) (I : Word → Prop) (base : Word) (m : Memory) : Prop where
  /-- A record is aligned. -/
  lined : base.toNat % 8 = 0
  /-- A record can be read. -/
  read : ∀ op, Span p.readable (record base op) 32
  /-- The records are inputs. -/
  fixed : ∀ op, Span I (record base op) 32
  /-- The first byte is the opcode. -/
  value : ∀ op, m (record base op) = op.toBitVec
  /-- The number of bytes of the opcode and its pushed bytes. -/
  width : ∀ op, readLE m (record base op + 24) 8 = OpcodeTable.width op

end BtcLean.Impl.ISA.Loop
