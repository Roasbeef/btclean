import SailVerifyZeroReader
import BtcLean.Impl.ISA.RV64.EvalZeroFirst

/-!
  # The first empty token from the RV64 EvalScript entry in Sail

  The interpreter begins with initialized static guards, a BASE script
  and a valid stack and prevector, as specified by Eval.Program. Only
  the linked interpreter, acquisition helper and reader can execute.
  The guard calls and token read run without a service transition.

  Checked claims:
  * On ordinary user RAM the checked instructions from entry through
    the first reader return retire with identical states in Sail.
  * For OP_0 and the zero-length PUSHDATA1, PUSHDATA2 and PUSHDATA4
    encodings the script cursor advances by 1, 2, 3 and 5 bytes.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.CoreZero

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Eval

set_option maxRecDepth 65536

variable {base sp data stop guard canary : Word} {r : Nat → Word} {m : Memory}
  {p : Permissions} {op : UInt8} {tail rest : List UInt8}

/-- The three linked functions have the interpreter's common load bias. -/
inductive EntryImages (base : Word) : Word → Array (BitVec 8) → Prop where
  | eval : EntryImages base base coreRV64EvalScript
  | guard : EntryImages base (base + 0x20f40a) coreRV64GuardAcquire
  | reader : EntryImages base (base + 0xa50a) coreRV64GetOp

private theorem entryGap (base : Word) : Gapped (EntryImages base) := by
  have callerSize : coreRV64EvalScript.size = 17230 := by decide +kernel
  have guardSize : coreRV64GuardAcquire.size = 226 := by decide +kernel
  have readerSize : coreRV64GetOp.size = 548 := by decide +kernel
  have guardPos : (base + 0x20f40a).toNat = (base.toNat + 2159626) % 2^64 := by
    rw [BitVec.toNat_add]; rfl
  have readerPos : (base + 0xa50a).toNat = (base.toNat + 42250) % 2^64 := by
    rw [BitVec.toNat_add]; rfl
  intro a left b right first second
  cases first <;> cases second
  case eval.eval | guard.guard | reader.reader => exact .inl ⟨rfl, rfl⟩
  all_goals exact .inr (by omega)

private theorem loaded {bytes : List UInt8}
    (prog : Program p m base sp guard canary r data stop bytes) :
    Loaded p (EntryImages base) m := by
  intro a code part
  cases part with
  | eval => exact ⟨prog.ready.exec, prog.ready.text, CoreSequence.fetches .eval⟩
  | guard => exact ⟨prog.ready.guardEx, prog.ready.guard, CoreSequence.fetches .guard⟩
  | reader => exact ⟨prog.reader.exec, prog.reader.code, CoreSequence.fetches .reader⟩

private theorem restrict {bytes : List UInt8}
    (prog : Program p m base sp guard canary r data stop bytes) :
    Program (withinImages p (EntryImages base)) m base sp guard canary r data stop bytes :=
  { prog with
    ready := { prog.ready with
      exec := member_access EntryImages.eval prog.ready.exec
      guardEx := member_access EntryImages.guard prog.ready.guardEx }
    reader := { prog.reader with
      exec := member_access EntryImages.reader prog.reader.exec } }

/-- Sail reaches the first dispatch with the same opcode, cursor,
counters, live registers, empty vector and saved interpreter frame. -/
theorem paired_firstZeroLength (ramOK : UserRAM p)
    (prog : Program p m base sp guard canary r data stop (op :: tail))
    (readable : Span p.readable data (op :: tail).length)
    (small : (op :: tail).length ≤ 10000)
    (parse : Script.Token.read op tail = some (⟨op, []⟩, rest)) :
    ∃ t, Relation.ReflTransGen (PairedIn p (EntryImages base)) ⟨base, r, m⟩ t ∧
      t.pc = base + 400 ∧ Live r sp t.regs ∧ t.regs 10 = 1 ∧ t.regs 22 = 0 ∧
      t.regs 23 = 0 ∧ t.regs 24 = -1 ∧ t.regs 27 = stop ∧ References t.mem sp ∧
      readLE t.mem (sp + 96) 8 = 0 ∧ readLE t.mem (sp + 72) 8 = 0 ∧
      readLE t.mem (sp + 112) 8 = r 12 &&& 64 ∧
      readLE t.mem (sp + 208) 8 = data + word (Script.Token.mk op []).byteSize ∧
      readLE t.mem (sp + 204) 4 = word op.toNat ∧ Output.Header t.mem (sp + 312) 0 0 0 ∧
      AfterRead r m t.mem sp ∧ ∃ saved, ExitFrame p saved t.mem base sp guard canary r := by
  obtain ⟨t, path, site, live, ok, ver, pos, flag, last, refs, depth, count, minimal, next,
    opcode, empty, after, saved, exit⟩ :=
      firstZeroLength (restrict prog) readable small parse
  refine ⟨t, paired_segment ramOK (entryGap base) (loaded prog) path ?_, site, live, ok, ver,
    pos, flag, last, refs, depth, count, minimal, next, opcode, empty, after, saved,
    { exit with exec := prog.ready.exec }⟩
  have even := prog.ready.exec.1
  rw [site, BitVec.toNat_add]
  change (base.toNat + 400) % 2^64 % 2 = 0
  omega

/-- For each empty push encoding and any trailing script bytes, Sail
returns success with the exact opcode and the cursor at those bytes. -/
theorem paired_zeroPush {width : Nat} (ramOK : UserRAM p)
    (prog : Program p m base sp guard canary r data stop (op :: tail))
    (readable : Span p.readable data (op :: tail).length)
    (small : (op :: tail).length ≤ 10000)
    (header : (op = 0 ∧ tail = rest ∧ width = 1) ∨
      (op = 76 ∧ tail = 0 :: rest ∧ width = 2) ∨
      (op = 77 ∧ tail = 0 :: 0 :: rest ∧ width = 3) ∨
      (op = 78 ∧ tail = 0 :: 0 :: 0 :: 0 :: rest ∧ width = 5)) :
    ∃ t, Relation.ReflTransGen (PairedIn p (EntryImages base)) ⟨base, r, m⟩ t ∧
      t.pc = base + 400 ∧ t.regs 10 = 1 ∧ readLE t.mem (sp + 204) 4 = word op.toNat ∧
      readLE t.mem (sp + 208) 8 = data + word width ∧ Output.Header t.mem (sp + 312) 0 0 0 := by
  have token : Script.Token.read op tail = some (⟨op, []⟩, rest) ∧
      (Script.Token.mk op []).byteSize = width := by
    rcases header with h | h | h | h <;> obtain ⟨rfl, rfl, rfl⟩ := h <;> exact ⟨rfl, rfl⟩
  obtain ⟨t, path, site, _, ok, _, _, _, _, _, _, _, _, next, opcode, empty, _⟩ :=
    paired_firstZeroLength ramOK prog readable small token.1
  rw [token.2] at next
  exact ⟨t, path, site, ok, opcode, next, empty⟩

set_option linter.hashCommand false in
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreZero.paired_firstZeroLength
set_option linter.hashCommand false in
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreZero.paired_zeroPush

end BtcLean.Impl.ISA.RV64.SailCheck.CoreZero
