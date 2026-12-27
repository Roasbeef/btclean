import BtcLean.Impl.ISA.Spend.StatusCode
import BtcLean.Impl.ISA.X86.InterpreterMultiClean
import BtcLean.Impl.ISA.X86.InterpreterMultiEnd
import BtcLean.Impl.ISA.X86.InterpreterMultiMatch

/-!
  # CHECKMULTISIG after its counts on x86-64

  Checked claims:
  * `bodyPhase`: with good counts and enough elements the handler ends as
    the rule of the reference says. This includes the error for a bad DER
    signature, the rule about the dummy element, and the VERIFY form.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter.Multi

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Core.SecpParse (Faithful)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open BtcLean.Script (Context SigVersion CheckContext)
open BtcLean.Secp256k1 (Point)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start first : Memory} {fs old out table tx cache : Word} {E : EvalCall}
  {mine : List (Word × Nat)} {k n i keys sigs room outCap : Nat}
  {last : List UInt8} {rows : List StackRow} {q : Nat → Word} {u : State}
  {post : State → Prop} {ctx : CheckContext} {c : Context} {verify : Bool}
  {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64}

/-- What the reference does after the match. The dummy element is the one
below the signatures. -/
def Finish (p : Permissions) (H : Heap (Data p)) (lib : Library) (post : State → Prop)
    (S : Word × Nat) (base start : Memory) (fs : Word) (E : EvalCall)
    (mine : List (Word × Nat)) (k n : Nat) (c : Context) (verify : Bool) (dummy : List UInt8)
    (rest : List (List UInt8)) : Except Script.ScriptError Bool → Prop
  | .error e => Failing p H lib post S base start fs E mine k (Spend.statusCode e).toNat
  | .ok ok => if c.flags.nullDummy = true ∧ dummy ≠ [] then
        Failing p H lib post S base start fs E mine k 27
      else Ending p H lib post S base start fs E mine k n verify ok rest

/-- The handler after the counts. -/
theorem bodyPhase (sha : lib.Covers (CoreSha.library p))
    (secp : lib.Covers (secpLibrary p encode pair)) (faithful : Faithful encode pair)
    (helpers : StackHelpers p base) (answers : Answers p H S base)
    (checker : c.checker = ctx.spendChecker.signatureChecker none none)
    (ph : Phase p H lib S base start fs E mine (k + 402) first n old room last out outCap rows)
    (spend : EvalSpend p H lib S base E table tx cache ctx c.flags c.sigVersion)
    (within : E.separator ≤ E.code.length) (few : keys ≤ 20) (good : sigs ≤ keys)
    (enough : keys + 3 + sigs ≤ rows.length)
    (dropAt : readLE first (E.sp + 28#64) 4 = word (keys + 2))
    (keysAt : readLE first (E.sp + 44#64) 4 = word keys)
    (totalAt : readLE first (E.sp + 40#64) 4 = word (keys + 3 + sigs))
    (leftAt : readLE first (E.sp + 48#64) 4 = word sigs)
    (indexAt : readLE first (E.sp + 56#64) 4 = word (keys + 3))
    (opcode : readLE first (E.sp + 180#64) 4 = codeOf verify)
    (site : CallSite E.sp fs q (evalEntry + 15983) u) (mem : u.mem = first)
    (frame : q 5 = E.sp + 1840#64) (script : q 12 = E.script) (yes : q 13 = 1)
    (low : (q 14).truncate 8 = 0#8) (count : q 15 = word keys)
    (one : u.regs 1 = out) (eight : u.regs 8 = out + word (24 * rows.length))
    (nine : u.regs 9 = word sigs)
    (next : Finish p H lib post S base start fs E mine k n c verify
      (rows[rows.length - (keys + 3 + sigs)]'(by omega)).bytes
      ((stackItems rows).drop (keys + sigs + 3)) (matched E c rows keys sigs)) :
    Served p lib post u := by
  refine matchPhase sha secp faithful checker ph spend within few good enough keysAt totalAt leftAt
    indexAt site mem frame yes count one eight nine
    (fun ok eq v g d cap site same bit r15 r0 r6 mid => ?_)
    (fun eq v g d cap site same status mid => ?_)
  · rw [eq] at next
    have stage := mid.stage ph.fixed ph.stage
    have drop := (ph.slot mid.keeps (o := 28#64) (i := 4) (by decide)).trans dropAt
    have opcode1 := (ph.slot mid.keeps (o := 180#64) (i := 4) (by decide)).trans opcode
    refine cleanPhase (total := keys + 1 + sigs) ph.fixed stage mid.script spend.flagsArg drop
      (by omega) site (same.1.trans frame) (same.2.1.trans script)
      (r15.trans (congrArg word (by omega))) (by omega) (by omega) r0 r6
      fun w g' site f5 f12 f13 f14 r0 r6 stage script' opcode2 => ?_
    have split : rows.take (rows.length - (keys + 1 + sigs + 1)) =
        rows.take (rows.length - (keys + 3 + sigs)) ++
          [rows[rows.length - (keys + 3 + sigs)]'(by omega)] := by
      rw [show rows.length - (keys + 1 + sigs + 1) = rows.length - (keys + 3 + sigs) + 1 by omega]
      exact (List.take_concat_get' _ _ _).symm
    have length : (rows.take (rows.length - (keys + 3 + sigs))).length =
        rows.length - (keys + 3 + sigs) := by simp
    have rest : stackItems (rows.take (rows.length - (keys + 3 + sigs))) =
        (stackItems rows).drop (keys + sigs + 3) := by
      simp only [stackItems, List.map_take, List.reverse_take, List.length_map]
      congr 1
      omega
    rw [split] at stage
    refine endPhase helpers answers ph.fixed spend.flagsArg stage (.of script')
      (opcode2.trans opcode1) site (f5.trans (same.1.trans frame))
      (f12.trans (same.2.1.trans script)) (f13.trans bit) (by rw [f14, same.2.2]; exact low) r0
      (r6.trans ?_) (by rw [rest]; exact next)
    rw [length]
    congr 3
    omega
  · rw [eq] at next
    have kept := calleeSaved_all.mp site.kept
    exact failPhase ph.fixed (mid.fewer.stage ph.fixed ph.stage) (.of mid.script)
      ⟨site.pc, site.top, kept.2.1.trans (same.1.trans frame),
        kept.2.2.1.trans (same.2.1.trans script), site.tls, site.direction⟩
      (by rw [kept.2.2.2.2.1, same.2.2]; exact low) status next

end BtcLean.Impl.ISA.X86.Interpreter.Multi
