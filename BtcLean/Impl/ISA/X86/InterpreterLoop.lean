import BtcLean.Impl.ISA.X86.InterpreterLoopCode
import BtcLean.Impl.ISA.X86.InterpreterStep

/-!
  # The loop of EvalScript over a whole script

  The proof follows the tokens of the script. Each step has the outcome of
  the reference step, so the loop has the outcome of the reference run.

  Checked claims:
  * On a simple script the loop leaves with the reference stack or with the
    status of the reference error.
  * The bound on stack elements and tokens is 682 together, because of the
    size limit of one request.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Spend (SimpleOpcode SimpleScript nextCount simpleEffect checkSigAnswer
  simpleState)
open BtcLean.Impl.ISA.X86.CheckSig
open BtcLean.Script (SigVersion SpendContext ScriptError Token Context ExecState)
open BtcLean.Script.Interpreter (run)
open BtcLean.Secp256k1 (Point)
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start : Memory} {fs table tx cache : Word} {E : EvalCall}
  {mine : List (Word × Nat)} {k j n pos : Nat} {stack : List (List UInt8)}
  {post : State → Prop} {ctx : SpendContext} {weight : Int} {c : Context}
  {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64}

/-- What follows a script that ran to its end. -/
def Passing (p : Permissions) (H : Heap (Data p)) (lib : Library) (post : State → Prop)
    (S : Word × Nat) (base start : Memory) (fs : Word) (E : EvalCall)
    (mine : List (Word × Nat)) (k : Nat) (stack : List (List UInt8)) : Prop :=
  ∀ v n old room last out cap rows, EvalSite fs E (evalEntry + 1344) v →
    v.regs 13 = E.altLast → v.regs 15 = E.altFirst → v.regs 14 = 1 → readLE v.mem E.err 4 = 0 →
    stackItems rows = stack →
    Stage H S base start E mine k v.mem n old room last out cap rows [] → Served p lib post v

/-- The exit of the loop agrees with the result of the reference run. -/
def Ended (p : Permissions) (H : Heap (Data p)) (lib : Library) (post : State → Prop)
    (S : Word × Nat) (base start : Memory) (fs : Word) (E : EvalCall)
    (mine : List (Word × Nat)) (k : Nat) : Except ScriptError ExecState → Prop
  | .ok s => ∀ a, Passing p H lib post S base start fs (E.at_ a) mine k s.stack
  | .error e => ∀ a,
      Failing p H lib post S base start fs (E.at_ a) mine k (Spend.statusCode e).toNat

/-- What follows the top of the loop with bytes left to read. -/
def Looping (p : Permissions) (H : Heap (Data p)) (lib : Library) (post : State → Prop)
    (S : Word × Nat) (base start : Memory) (fs : Word) (E : EvalCall)
    (mine : List (Word × Nat)) (k n : Nat) (stack : List (List UInt8)) : Prop :=
  ∀ v old room last out cap rows, EvalSite fs E (evalEntry + 490) v → stackItems rows = stack →
    Stage H S base start E mine k v.mem n old room last out cap rows [] → Served p lib post v

/-- Unused requests do not matter. -/
theorem Failing.more {status : Nat} (h : Failing p H lib post S base start fs E mine k status) :
    Failing p H lib post S base start fs E mine (k + j) status :=
  fun v n old room last out cap rows site a b c d stage =>
    h v n old room last out cap rows site a b c d stage.fewer

/-- The same for a script that ran to its end. -/
theorem Passing.more (h : Passing p H lib post S base start fs E mine k stack) :
    Passing p H lib post S base start fs E mine (k + j) stack :=
  fun v n old room last out cap rows site a b c d items stage =>
    h v n old room last out cap rows site a b c d items stage.fewer

/-- The end of the loop when the script is used up. -/
private theorem finished (fixed : EvalFixed p H lib S base start fs E)
    (cursor : E.cursor = E.stop) (few : stack.length ≤ 1000)
    (next : ∀ a, Passing p H lib post S base start fs (E.at_ a) mine k stack) :
    Checking p H lib post S base start fs E mine k n stack := by
  intro u old room last out cap rows site r13 r15 r2 items h
  have linked := fixed.linked.work fixed.ses h.work
  have room' := fixed.frame.room fixed.ses (by decide)
  have write := err_write fixed
  have len : rows.length ≤ 1000 := by rw [← stackItems_length, items]; exact few
  have at_ := (h.cells (184#64, 8, E.cursor) (by simp [EvalCall.cells])).trans cursor
  have end_ := h.cells (144#64, 8, E.stop) (by simp [EvalCall.cells])
  have closed := h.cells (96#64, 4, 0) (by simp [EvalCall.cells])
  have one := h.cells (66#64, 1, 1) (by simp [EvalCall.cells])
  have errAt := h.cells (152#64, 8, E.err) (by simp [EvalCall.cells])
  have alt := h.cells (320#64, 8, E.altFirst) (by simp [EvalCall.cells])
  have altEnd := h.cells (328#64, 8, E.altLast) (by simp [EvalCall.cells])
  obtain ⟨pc, r, f, m, fsV⟩ := u
  obtain ⟨pcE, top, frame, script, tls, df⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, t, path, pcT, tlsT, topT, frameT, scriptT, s13, s15, s14, heap, keep, same⟩ :=
    loopEnd linked room' top frame r13 r15 r2 len at_ end_ closed one errAt alt altEnd
      fixed.errSome write (f := f) (fs := fsV)
  have h1 := (h.changes fixed keep (by decide) (by decide)).status fixed
    (storeLE_changes (v := 0) (a := E.err) (n := 4))
  refine .code path (next E.cursor t n old room last out cap rows
    ⟨pcT, topT, frameT, scriptT.trans script, tlsT, path.direction.trans df⟩ s13 s15 s14 ?_ items
    (same.symm ▸ h1))
  change readLE t.mem E.err 4 = 0
  rw [same, StackReads.four]
  decide

/-- The loop starts again while there are bytes left. -/
private theorem again (fixed : EvalFixed p H lib S base start fs E)
    (cursor : E.cursor = E.data + word pos) (inside : pos < E.code.length)
    (few : stack.length ≤ 1000)
    (next : Looping p H lib post S base start fs E mine k n stack) :
    Checking p H lib post S base start fs E mine k n stack := by
  intro u old room last out cap rows site r13 r15 r2 items h
  have linked := fixed.linked.work fixed.ses h.work
  have room' := fixed.frame.room fixed.ses (by decide)
  have len : rows.length ≤ 1000 := by rw [← stackItems_length, items]; exact few
  have at_ := (h.cells (184#64, 8, E.cursor) (by simp [EvalCall.cells])).trans cursor
  have end_ := h.cells (144#64, 8, E.stop) (by simp [EvalCall.cells])
  have before : (E.data + word pos).toNat < E.stop.toNat := by
    have small := fixed.small
    have bound := fixed.read.1
    have v1 : (word pos).toNat = pos := Counts.value (by omega)
    have v2 : (word E.code.length).toNat = E.code.length := Counts.value (by omega)
    have last := (fixed.read.2 (E.code.length - 1) (by omega)).1
    rw [BitVec.toNat_add, BitVec.toNat_ofNat] at last
    unfold EvalCall.stop
    rw [BitVec.toNat_add, BitVec.toNat_add, v1, v2]
    omega
  obtain ⟨pc, r, f, m, fsV⟩ := u
  obtain ⟨pcE, top, frame, script, tls, df⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, t, path, pcT, tlsT, topT, frameT, scriptT, keep⟩ :=
    loopAgain linked room' top frame r13 r15 r2 len at_ end_ before (f := f) (fs := fsV)
  exact .code path (next t old room last out cap rows
    ⟨pcT, topT, frameT, scriptT.trans script, tlsT, path.direction.trans df⟩ items
    (h.changes fixed keep (by decide) (by decide)))

/-- An outcome of one token goes on to the outcome of the script. -/
private theorem continues {e : Except ScriptError (List (List UInt8))}
    {f : List (List UInt8) → Except ScriptError ExecState} {a : Word}
    (next : Ended p H lib post S base start fs E mine k (e.bind f))
    (loop : ∀ rows, e = .ok rows → Ended p H lib post S base start fs (E.at_ a) mine k (f rows) →
      Checking p H lib post S base start fs (E.at_ a) mine (k + j) n rows) :
    Outcome p H lib post S base start fs (E.at_ a) mine (k + j) n e := by
  cases e with
  | error e => exact (next a).more
  | ok rows =>
    refine loop rows rfl ?_
    change Ended p H lib post S base start fs E mine k (f rows) at next
    cases result : f rows with
    | error e => rw [result] at next; exact next
    | ok s => rw [result] at next; exact next

/-- One step of the reference run in the form of the machine step. -/
private theorem run_token {op : UInt8} {tail after : List UInt8} {t : Token}
    (read : Token.read op tail = some (t, after)) (simple : SimpleOpcode op)
    (few : stack.length < 1000) (counted : n ≤ 201) {position : Nat}
    (old : c.sigVersion.isPreTapscript = true)
    (checker : c.checker = ctx.signatureChecker none none) :
    run c (op :: tail) (simpleState stack n position weight) =
      (tokenEffect c.flags ctx c.sigVersion c.script op t.data n stack).bind fun rows =>
        run c after (simpleState rows (nextCount op n) (position + 1) weight) := by
  rw [Spend.run_simple read simple few counted old checker, tokenEffect]
  split
  · rfl
  split
  · rfl
  · rfl

/-- The loop agrees with the reference on a simple script. -/
theorem loopRuns (services : Services p H lib S base encode pair)
    (checker : c.checker = ctx.signatureChecker none none) {tokens : Nat} {rest : List UInt8}
    (simple : SimpleScript tokens rest) :
    ∀ (E : EvalCall) (pos n position : Nat) (stack : List (List UInt8)),
      EvalFixed p H lib S base start fs E →
      EvalSpend p H S base E table tx cache ctx c.flags c.sigVersion →
      E.code = c.script → E.code.drop pos = rest → pos ≤ E.code.length →
      E.cursor = E.data + word pos → stack.length + tokens ≤ 682 → n ≤ 201 →
      Ended p H lib post S base start fs E mine k
        (run c rest (simpleState stack n position weight)) →
      (rest ≠ [] →
        Looping p H lib post S base start fs E mine (k + 23 * tokens) n stack) ∧
      Checking p H lib post S base start fs E mine (k + 23 * tokens) n stack := by
  have lengths {op : UInt8} {tail : List UInt8} {E : EvalCall} {pos : Nat}
      (drop : E.code.drop pos = op :: tail) (inside : pos ≤ E.code.length) :
      E.code.length = pos + (op :: tail).length := by
    have := congrArg List.length drop
    rw [List.length_drop] at this
    omega
  induction simple using SimpleScript.rule with
  | done =>
    intro E pos n position stack fixed spend code drop inside cursor few counted next
    have all : pos = E.code.length := by
      have := congrArg List.length drop
      rw [List.length_drop, List.length_nil] at this
      omega
    rw [run] at next
    exact ⟨fun some => absurd rfl some,
      finished fixed (cursor.trans (by rw [all]; rfl)) (by omega) fun a => (next a).more⟩
  | @broken tokens op tail read =>
    intro E pos n position stack fixed spend code drop inside cursor few counted next
    have size := lengths drop inside
    rw [List.length_cons] at size
    suffices top : Looping p H lib post S base start fs E mine (k + 23 * (tokens + 1)) n stack from
      ⟨fun _ => top, again fixed cursor (by omega) (by omega) top⟩
    intro v old room last out cap rows site items h
    have len : rows.length ≤ 1024 := by rw [← stackItems_length, items]; omega
    refine oneToken (k := k + 23 * tokens) services fixed spend h len counted site cursor inside
      drop (fun some => absurd read some) ?_
    rw [read]
    have result : run c (op :: tail) (simpleState stack n position weight) =
        .error .badOpcode := by
      rw [run]
      split
      · rfl
      · rename_i found
        rw [read] at found
        cases found
    rw [result] at next
    exact fun a => (next a).more
  | @token tokens op tail after t read simple rest ih =>
    intro E pos n position stack fixed spend code drop inside cursor few counted next
    have size := lengths drop inside
    obtain ⟨-, -, afterEq, sizes⟩ := Token.read_consumes read
    suffices top : Looping p H lib post S base start fs E mine (k + 23 * (tokens + 1)) n stack from
      ⟨fun _ => top, again fixed cursor (by rw [List.length_cons] at size; omega) (by omega) top⟩
    intro v old room last out cap rows site items h
    have len : rows.length ≤ 1024 := by rw [← stackItems_length, items]; omega
    refine oneToken (k := k + 23 * tokens) services fixed spend h len counted site cursor inside
      drop (fun _ => simple) ?_
    have pre : c.sigVersion.isPreTapscript = true := by
      rcases spend.ecdsa with eq | eq <;> rw [eq] <;> rfl
    rw [run_token read simple (by omega) counted pre checker] at next
    rw [read, items]
    change Outcome p H lib post S base start fs (E.at_ (E.data + word (pos + t.byteSize))) mine
      (k + 23 * tokens) (nextCount op n) _
    rw [← code] at next
    refine continues next fun rows' done next' => ?_
    have fewer : rows'.length ≤ stack.length + 1 ∧ nextCount op n ≤ 201 := by
      unfold tokenEffect at done
      split at done
      · cases done
      split at done
      · cases done
      · exact ⟨Spend.simpleEffect_length done, by omega⟩
    have drop' : E.code.drop (pos + t.byteSize) = after := by
      rw [← List.drop_drop, drop, ← afterEq]
    exact (ih (E.at_ (E.data + word (pos + t.byteSize))) (pos + t.byteSize) (nextCount op n)
      (position + 1) rows' (fixed.at_ _) (spend.at_ _) code drop'
      (by change _ ≤ E.code.length; omega) rfl (by omega) fewer.2
      next').2

end BtcLean.Impl.ISA.X86.Interpreter
