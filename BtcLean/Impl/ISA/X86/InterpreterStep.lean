import BtcLean.Impl.ISA.X86.InterpreterOutcome
import BtcLean.Impl.ISA.X86.InterpreterTokenRead

/-!
  # One full step of the interpreter

  The step starts at the top of the loop. It reads a token, checks it, and
  runs the handler of its opcode.

  Checked claims:
  * A truncated push fails with the status for a bad opcode.
  * A long payload and the 202nd counted opcode fail with their own status.
  * Every other token of a simple script has the outcome of the reference step.
  * One step makes at most 23 requests for storage.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Spend (SimpleOpcode nextCount simpleEffect checkSigAnswer)
open BtcLean.Impl.ISA.X86.CheckSig
open BtcLean.Script (SigVersion SpendContext ScriptError Token)
open BtcLean.Secp256k1 (Point)
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start : Memory} {fs old out table tx cache : Word} {E : EvalCall}
  {mine : List (Word × Nat)} {k n room cap pos : Nat} {last data tail : List UInt8}
  {rows : List StackRow} {u : State} {post : State → Prop} {op : UInt8}
  {ctx : SpendContext} {flags : Script.Flags} {version : SigVersion}
  {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64}

/-- The facts about the checker do not depend on the position. -/
theorem EvalSpend.at_ (h : EvalSpend p H S base E table tx cache ctx flags version) (c : Word) :
    EvalSpend p H S base (E.at_ c) table tx cache ctx flags version :=
  ⟨h.spend, h.entry, h.entryRead, h.entryOwn, h.entryAway, h.flagsArg, h.ecdsa, h.versionArg⟩

/-- The reference result of one token of a simple script. -/
def tokenEffect (flags : Script.Flags) (ctx : SpendContext) (version : SigVersion)
    (code : List UInt8) (op : UInt8) (data : List UInt8) (n : Nat) (stack : List (List UInt8)) :
    Except ScriptError (List (List UInt8)) :=
  if 520 < data.length then .error .pushSize
  else if 201 < nextCount op n then .error .opCount
  else simpleEffect (checkSigAnswer flags ctx version code) op data stack

/-- The version is one of the two for ECDSA. -/
theorem EvalSpend.versions (h : EvalSpend p H S base E table tx cache ctx flags version) :
    E.version = 0 ∨ E.version = 1 := by
  rw [h.versionArg, versionWord]
  split
  · exact .inl rfl
  · exact .inr rfl

/-- The counted opcodes of a simple script have a handler. -/
theorem SimpleOpcode.named (simple : SimpleOpcode op) (counted : ¬op.toNat ≤ 0x4e) :
    Named op.toNat := by
  rcases simple with push | simple
  · exact absurd push counted
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at simple
    rcases simple with rfl | rfl | rfl | rfl | rfl <;> decide

/-- The checks after the reader and the handler. -/
theorem tokenChecked (services : Services p H lib S base encode pair)
    (fixed : EvalFixed p H lib S base start fs E)
    (spend : EvalSpend p H S base E table tx cache ctx flags version)
    (h : Stage H S base start E mine (k + 22) u.mem n old room data out cap rows [])
    (few : rows.length ≤ 1024) (counted : n ≤ 201) (simple : SimpleOpcode op)
    (site : EvalSite fs E (evalEntry + 533) u) (value : u.regs 0 = 1)
    (opcode : readLE u.mem (E.sp + 180#64) 4 = word op.toNat)
    (next : Outcome p H lib post S base start fs E mine k (nextCount op n)
      (tokenEffect flags ctx version E.code op data n (stackItems rows))) :
    Served p lib post u := by
  have linked := fixed.linked.work fixed.ses h.work
  have room' := fixed.frame.room fixed.ses (by decide)
  have write := err_write fixed
  have table' := services.dispatch h.work
  have byte : op.toNat < 256 := op.toNat_lt
  have small : data.length < 2 ^ 32 := by have := h.payload.fits; have := h.payload.small; omega
  have errAt := h.cells (152#64, 8, E.err) (by simp [EvalCall.cells])
  have alt := h.cells (320#64, 8, E.altFirst) (by simp [EvalCall.cells])
  have altEnd := h.cells (328#64, 8, E.altLast) (by simp [EvalCall.cells])
  have versionAt := h.cells (168#64, 4, E.version) (by simp [EvalCall.cells])
  have enabled := h.cells (112#64, 4, E.closed) (by simp [EvalCall.cells])
  have minimal := h.cells (68#64, 4, 0) (by simp [EvalCall.cells])
  have begin_ := h.payload.first
  have stop := h.payload.last
  rw [BitVec.add_assoc] at stop
  obtain ⟨pc, r, f, m, fsV⟩ := u
  obtain ⟨pcE, top, frame, script, tls, df⟩ := site
  dsimp only at *
  subst pcE tls
  unfold tokenEffect at next
  by_cases long : 520 < data.length
  · rw [ite_eq_left long] at next
    obtain ⟨-, t, path, failed⟩ := tokenLong linked room' top frame value begin_ stop long small
      errAt alt altEnd fixed.errSome write (f := f) (fs := fsV)
    exact .code path (next.next fixed h (script ▸ failed) (path.direction.trans df) (by decide))
  rw [ite_eq_right long] at next
  by_cases push : op.toNat ≤ 0x4e
  · rw [nextCount, ite_eq_left push, ite_eq_right (by omega)] at next
    unfold simpleEffect at next
    rw [ite_eq_left push] at next
    obtain ⟨-, t, path, pcT, tlsT, topT, frameT, scriptT, memT⟩ := tokenPush linked room' top frame
      value begin_ stop (by omega) opcode push versionAt spend.versions enabled minimal (f := f)
      (fs := fsV)
    exact .code path (pushOpcode fixed (memT.symm ▸ h.fewer (k := k + 2) (j := 20)) few
      ⟨pcT, topT, frameT, scriptT.trans script, tlsT, path.direction.trans df⟩ (by omega) next)
  have named := SimpleOpcode.named simple push
  have big : 96 < op.toNat := by
    simp only [Named, List.mem_cons, List.not_mem_nil, or_false] at named
    omega
  rw [nextCount, ite_eq_right push] at next
  obtain ⟨-, t, path, pcT, tlsT, topT, frameT, scriptT, oneT, codeT, memT⟩ := tokenCounted linked
    room' top frame value begin_ stop (by omega) opcode big byte versionAt spend.versions h.count
    (f := f) (fs := fsV)
  have dfT := path.direction.trans df
  have keep : Changes (spots E.sp [(100#64, 4)]) m
      (storeLE 4 m (E.sp + 100#64) (word (n + 1))) := by spot_changes
  have count : readLE (storeLE 4 m (E.sp + 100#64) (word (n + 1))) (E.sp + 100#64) 4 =
      word (n + 1) := by
    rw [StackReads.four]
    exact Counts.low (by omega)
  have h1 := h.recount fixed keep count
  have linked1 := fixed.linked.work fixed.ses h1.work
  have table1 := services.dispatch h1.work
  have opcode1 : readLE (storeLE 4 m (E.sp + 100#64) (word (n + 1))) (E.sp + 180#64) 4 =
      word op.toNat := by rw [StackReads.skip _ _ (by decide)]; exact opcode
  refine .code path ?_
  obtain ⟨pcU, rU, fU, mU, fsU⟩ := t
  dsimp only at *
  subst pcU tlsT memT
  by_cases many : 201 < n + 1
  · rw [ite_eq_left many] at next
    obtain rfl : n = 201 := by omega
    obtain ⟨-, t, path, failed⟩ := tokenMany linked1 room' topT frameT count
      (h1.cells (152#64, 8, E.err) (by simp [EvalCall.cells]))
      (h1.cells (320#64, 8, E.altFirst) (by simp [EvalCall.cells]))
      (h1.cells (328#64, 8, E.altLast) (by simp [EvalCall.cells])) fixed.errSome write (f := fU)
      (fs := fsU)
    exact .code path (next.next fixed h1 ((scriptT.trans script) ▸ failed)
      (path.direction.trans dfT) (by decide))
  · rw [ite_eq_right many] at next
    obtain ⟨-, t, path, pcV, tlsV, topV, frameV, scriptV, oneV, codeV, memV⟩ := tokenNamed linked1
      room' table1 services.tableRead topT frameT codeT named count (by omega)
      (h1.cells (112#64, 4, E.closed) (by simp [EvalCall.cells])) (f := fU) (fs := fsU)
    exact .code path (namedOpcode services fixed spend (memV.symm ▸ h1) few named
      ⟨pcV, topV, frameV, scriptV.trans (scriptT.trans script), tlsV, path.direction.trans dfT⟩
      (oneV.trans oneT) codeV (by rw [memV]; exact opcode1) next)

/-- What follows one token at the top of the loop. A truncated push fails. -/
def TokenOutcome (p : Permissions) (H : Heap (Data p)) (lib : Library) (post : State → Prop)
    (S : Word × Nat) (base start : Memory) (fs : Word) (E : EvalCall)
    (mine : List (Word × Nat)) (k n pos : Nat) (flags : Script.Flags) (ctx : SpendContext)
    (version : SigVersion) (op : UInt8) (stack : List (List UInt8)) :
    Option (Token × List UInt8) → Prop
  | none => ∀ c, Failing p H lib post S base start fs (E.at_ c) mine k 15
  | some (t, _) => Outcome p H lib post S base start fs (E.at_ (E.data + word (pos + t.byteSize)))
      mine k (nextCount op n) (tokenEffect flags ctx version E.code op t.data n stack)

/-- One full step from the top of the loop. -/
theorem oneToken (services : Services p H lib S base encode pair)
    (fixed : EvalFixed p H lib S base start fs E)
    (spend : EvalSpend p H S base E table tx cache ctx flags version)
    (h : Stage H S base start E mine (k + 23) u.mem n old room last out cap rows [])
    (few : rows.length ≤ 1024) (counted : n ≤ 201)
    (site : EvalSite fs E (evalEntry + 490) u) (cursor : E.cursor = E.data + word pos)
    (inside : pos ≤ E.code.length) (rest : E.code.drop pos = op :: tail)
    (simple : Token.read op tail ≠ none → SimpleOpcode op)
    (next : TokenOutcome p H lib post S base start fs E mine k n pos flags ctx version op
      (stackItems rows) (Token.read op tail)) : Served p lib post u := by
  refine h.token (k := k + 22) fixed site cursor inside fun v new cap' c site read h1 => ?_
  rw [rest] at read h1
  cases token : Token.read op tail with
  | none =>
    rw [token] at next
    simp only [ReadResult, Scan.read, token] at read
    have fixed1 := fixed.at_ c
    have linked := fixed.linked.work fixed.ses h1.work
    have room' := fixed.frame.room fixed.ses (by decide)
    have write := err_write fixed
    have errAt := h1.cells (152#64, 8, E.err) (by simp [EvalCall.cells, EvalCall.at_])
    have alt := h1.cells (320#64, 8, E.altFirst) (by simp [EvalCall.cells])
    have altEnd := h1.cells (328#64, 8, E.altLast) (by simp [EvalCall.cells])
    obtain ⟨pc, r, f, m, fsV⟩ := v
    obtain ⟨pcE, top, frame, script, tls, df⟩ := site
    dsimp only at *
    subst pcE tls
    obtain ⟨-, t, path, failed⟩ := tokenFailed linked room' top frame read.1 errAt alt altEnd
      fixed.errSome write (f := f) (fs := fsV)
    exact .code path ((next c).next fixed1 h1 (script ▸ failed) (path.direction.trans df)
      (by decide))
  | some found =>
    obtain ⟨t, after⟩ := found
    rw [token] at next
    simp only [ReadResult, Scan.read, token] at read
    obtain ⟨value, opcode, at_⟩ := read
    obtain rfl := (Token.read_consumes token).1
    rw [BitVec.add_assoc, Counts.add] at at_
    subst at_
    have data : Output.payload (t.opcode :: tail) = t.data := by
      simp only [Output.payload, Scan.read, token]
    rw [data] at h1
    exact tokenChecked services (fixed.at_ _) (spend.at_ _) h1 few counted
      (simple (by simp [token])) ⟨site.1, site.2, site.3, site.4, site.5, site.6⟩ value opcode next

end BtcLean.Impl.ISA.X86.Interpreter
