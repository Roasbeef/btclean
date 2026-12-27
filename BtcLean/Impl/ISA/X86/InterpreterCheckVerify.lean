import BtcLean.Impl.ISA.X86.InterpreterCheck
import BtcLean.Impl.ISA.X86.InterpreterCheckVerifyCode
import BtcLean.Impl.ISA.X86.InterpreterVerify

/-!
  # CHECKSIGVERIFY on x86-64

  Checked claims:
  * `checkVerifyOpcode`: CHECKSIGVERIFY removes the signature and the key if
    the signature is valid. Otherwise the script fails. It uses at most 22
    requests.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open BtcLean.Script (SigVersion CheckContext)
open BtcLean.Secp256k1 (Point)
open Core.SecpParse (Faithful)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start : Memory} {fs old out table tx cache : Word} {E : EvalCall}
  {mine : List (Word × Nat)} {k n room cap : Nat} {last : List UInt8}
  {rows : List StackRow} {row second : StackRow} {u : State} {post : State → Prop}
  {ctx : CheckContext} {flags : Script.Flags} {version : SigVersion}
  {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64}

/-- What follows CHECKSIGVERIFY for each reference answer. -/
def Verified (p : Permissions) (H : Heap (Data p)) (lib : Library) (post : State → Prop)
    (S : Word × Nat) (base start : Memory) (fs : Word) (E : EvalCall)
    (mine : List (Word × Nat)) (k n : Nat) (rest : List (List UInt8)) :
    Except Script.ScriptError Bool → Prop
  | .ok true => Checking p H lib post S base start fs E mine k n rest
  | .ok false => Failing p H lib post S base start fs E mine k 13
  | .error _ => Failing p H lib post S base start fs E mine k 23

/-- The CHECKSIGVERIFY handler from its first instruction to the end of the
opcode. -/
theorem checkVerifyOpcode (sha : lib.Covers (CoreSha.library p))
    (secp : lib.Covers (secpLibrary p encode pair)) (faithful : Faithful encode pair)
    (answers : Answers p H S base) (fixed : EvalFixed p H lib S base start fs E)
    (spend : EvalSpend p H lib S base E table tx cache ctx flags version)
    (within : E.separator ≤ E.code.length)
    (h : Stage H S base start E mine (k + 22) u.mem n old room last out cap
      (rows ++ [second] ++ [row]) [])
    (site : EvalSite fs E (evalEntry + 3420) u)
    (opcode : readLE u.mem (E.sp + 180#64) 4 = word 0xad)
    (next : Verified p H lib post S base start fs E mine k n (stackItems rows)
      (Spend.checkSigAnswerBy flags ctx version E.scriptCode second.bytes row.bytes)) :
    Served p lib post u := by
  refine checkOperands sha secp faithful answers fixed spend within h site opcode ?_
  cases answer : Spend.checkSigAnswerBy flags ctx version E.scriptCode second.bytes row.bytes with
  | error e =>
    rw [answer] at next
    exact next
  | ok bit =>
    rw [answer] at next
    intro v old room last out cap rows ptr site bitAt code items stage
    have linked := fixed.linked.work fixed.ses stage.work
    have room' := fixed.frame.room fixed.ses (by decide)
    have cell (o : Word) (i : Nat) (w : Word) (mem : (o, i, w) ∈ E.cells) :
        readLE v.mem (E.sp + o) i = w := stage.cells _ mem
    obtain ⟨-, t, path, rest⟩ := site.arrives (checkVerifyEnd linked room' site.top site.frame
      bitAt code (cell 152#64 8 E.err (by simp [EvalCall.cells]))
      (cell 320#64 8 E.altFirst (by simp [EvalCall.cells]))
      (cell 328#64 8 E.altLast (by simp [EvalCall.cells])) fixed.errSome (err_write fixed))
    refine .code path ?_
    cases bit
    · simp only [Bool.false_eq_true, ↓reduceIte] at rest
      exact Failing.next (j := 0) next fixed stage (site.script ▸ rest)
        (path.direction.trans site.direction) (by decide)
    · simp only [↓reduceIte] at rest
      obtain ⟨pcT, tlsT, regs, same⟩ := rest
      exact verifyPop fixed (same.symm ▸ stage) ⟨pcT, regs ▸ site.top, regs ▸ site.frame,
        regs ▸ site.script, tlsT, path.direction.trans site.direction⟩ (items ▸ next)

end BtcLean.Impl.ISA.X86.Interpreter
