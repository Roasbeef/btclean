import BtcLean.Impl.ISA.X86.LoopImageSteady
import BtcLean.Impl.ISA.X86.TreeScanWrong

/-!
  # The functions that read a tapscript before it runs on x86-64

  verifyWitnessProgram looks for an OP_SUCCESS opcode with ScriptHasOpSuccess
  and then calls checkScriptParses. Both use the tokenizer, which makes an error
  for a truncated push.

  Checked claim: the functions and their tables depend only on the inputs. They
  serve a later memory with the same inputs, and a routine with more inputs.
-/

namespace BtcLean.Impl.ISA.X86.WitnessTree

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (record word)

/-- The code of the scanner, the parser and the tokenizer with its errors. The
runtime calls may use `d` bytes of stack. An error costs at most `fee`. -/
structure LeafTools (p : Permissions) (lib : Library) (H : GoHeap) (d fee : Nat)
    (I : Word → Prop) (start : Memory) : Prop where
  /-- The mapped memory has canonical addresses. -/
  user : Canonical p
  /-- The errors of the tokenizer. -/
  errors : Loop.ErrorCode p lib H d I start
  /-- The tokenizer. -/
  next : Linked p I start (btcdAMD64NextBase, btcdAMD64Next)
  /-- ScriptHasOpSuccess. -/
  scan : Linked p I start (btcdAMD64ScanBase, btcdAMD64Scan)
  /-- checkScriptParses. -/
  parser : Linked p I start (btcdAMD64CheckScriptParsesBase, btcdAMD64CheckScriptParses)
  /-- The tables of the opcodes. -/
  tables : Opcodes p I start
  /-- The message and the error object. -/
  pay : ∀ n ≤ 128, H.charge n + H.charge 24 ≤ fee

variable {p : Permissions} {lib : Library} {H : GoHeap} {d fee : Nat} {I J : Word → Prop}
  {start m : Memory}

/-- The error code depends only on the inputs. -/
theorem _root_.BtcLean.Impl.ISA.X86.Loop.ErrorCode.steady (h : Loop.ErrorCode p lib H d I start)
    (tables : Opcodes p I start) (same : ∀ x, I x → J x ∧ m x = start x) :
    Loop.ErrorCode p lib H d J m where
  box := h.box.steady same
  boxes := h.boxes
  type := h.type.steady same
  join := h.join.steady same
  joins := h.joins
  joinFour := h.joinFour.steady same
  joinsFour := h.joinsFour
  names op := by
    have row := PayToHash.opcode_row tables.records op
    have at8 := read_steady (row.field 8 8 (by decide)) same
    have at16 := read_steady (row.field 16 8 (by decide)) same
    change Tokenizer.InData _ (readLE m (record btcdAMD64OpcodesBase op + BitVec.ofNat 64 8) 8)
      (readLE m (record btcdAMD64OpcodesBase op + BitVec.ofNat 64 16) 8) ∧
      4 ≤ (readLE m (record btcdAMD64OpcodesBase op + BitVec.ofNat 64 16) 8).toNat ∧
      (readLE m (record btcdAMD64OpcodesBase op + BitVec.ofNat 64 16) 8).toNat ≤ 22
    rw [at8, at16]
    exact h.names op
  data := h.data

/-- The functions serve a later memory with more inputs. -/
theorem LeafTools.steady (h : LeafTools p lib H d fee I start)
    (same : ∀ x, I x → J x ∧ m x = start x) : LeafTools p lib H d fee J m where
  user := h.user
  errors := h.errors.steady h.tables same
  next := h.next.steady same
  scan := h.scan.steady same
  parser := h.parser.steady same
  tables := h.tables.steady same
  pay := h.pay

end BtcLean.Impl.ISA.X86.WitnessTree
