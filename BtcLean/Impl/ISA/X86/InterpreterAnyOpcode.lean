import BtcLean.Impl.ISA.X86.InterpreterJump
import BtcLean.Impl.ISA.X86.InterpreterSize
import BtcLean.Impl.ISA.X86.InterpreterTokenRead

/-!
  # One step for any opcode on x86-64

  The reader has returned a token. The loop now sorts out long payloads, too
  many opcodes, disabled opcodes and opcodes in a branch that does not run.
  What remains is the handler, which has its own proof.

  Checked claims:
  * `Between.token`: the reader keeps the whole state and stores the payload.
  * `anyOpcode`: from the return of the reader on, the step has the result
    of the reference for each of the 256 opcodes if its handler has.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Spend (countAfter Reached handle step_eq)
open BtcLean.Impl.ISA.X86.CheckSig
open BtcLean.Script (ConditionStack Context ExecState Opcode SpendContext Token)
open BtcLean.Script.Interpreter (checkStackSize)
open BtcLean.Secp256k1 (Point)
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start : Memory} {fs table tx cache : Word} {E : EvalCall} {ctx : SpendContext}
  {c : Context} {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64}
  {mine : List (Word × Nat)} {k cost next pos : Nat} {s : ExecState} {L : Layout} {u : State}
  {post : State → Prop} {t : Token}

/-- The loop reads the token at the cursor. -/
theorem Between.token (fixed : EvalFixed p H lib S base start fs E)
    (h : Between H S base start E mine (k + 1) u.mem s L)
    (site : EvalSite fs E (evalEntry + 490) u)
    (cursor : E.cursor = E.data + word pos) (inside : pos ≤ E.code.length)
    (next : ∀ v new cap z, EvalSite fs E (evalEntry + 533) v →
      ReadResult (E.code.drop pos) (E.data + word pos) z (readLE v.mem (E.sp + 180#64) 4)
        (v.regs 0) →
      Between H S base start (E.at_ z) mine k v.mem s
        (L.main new cap (Output.payload (E.code.drop pos)) L.out L.cap L.rows) →
      Served p lib post v) : Served p lib post u := by
  refine Stage.token (E := (E.during s L).owning L.blocks) (h.stage.fixed fixed.during)
    h.stage.restart ⟨site.1, site.2, site.3, site.4, site.5, site.6⟩ cursor inside
    fun v new cap z site' read stage => ?_
  exact next v new cap z ⟨site'.1, site'.2, site'.3, site'.4, site'.5, site'.6⟩ read
    (h.resume fixed h.items stage)

/-- The slot for the first false conditional says if the branch runs. -/
private theorem during_test (small : s.conditions.length ≤ 10000) :
    noneClosed (E.during s L).closed = s.conditions.all id := by
  cases run : s.conditions.all id with
  | true => rw [EvalCall.during_closed run]; decide
  | false =>
    have some : (ConditionStack.ofList s.conditions).allTrue = false :=
      (ConditionStack.allTrue_ofList _).trans run
    rw [ConditionStack.allTrue] at some
    obtain ⟨i, at_⟩ : ∃ i, (ConditionStack.ofList s.conditions).firstFalse = Option.some i := by
      cases first : (ConditionStack.ofList s.conditions).firstFalse with
      | none => rw [first] at some; cases some
      | some i => exact ⟨i, rfl⟩
    have lt : i < s.conditions.length := by
      have found : s.conditions.reverse.findIdx? (· == false) = Option.some i := at_
      have := (List.findIdx?_eq_some_iff_getElem.mp found).1
      simpa using this
    have value : (E.during s L).closed = word i := by
      change ((ConditionStack.ofList s.conditions).firstFalse.map word).getD _ = _
      rw [at_]
      rfl
    rw [value]
    change (BitVec.zeroExtend 64 (BitVec.truncate 32 (word i)) == _) = false
    rw [Counts.low (by omega)]
    have : (word i).toNat = i := Counts.value (by omega)
    apply beq_false_of_ne
    intro same
    have := congrArg BitVec.toNat same
    rw [Counts.value (by omega)] at this
    have right : (BitVec.zeroExtend 64 (BitVec.truncate 32 18446744073709551615#64)).toNat =
        4294967295 := by decide
    omega

/-- After the reader the step has the result of the reference. -/
theorem anyOpcode (around : EvalAround p H lib S base start fs E table tx cache ctx c encode pair)
    (exec : EvalExec S E) (h : Between H S base start E mine (k + cost) u.mem s L)
    (payload : L.last = t.data) (cursor : E.cursor = E.data + word next)
    (inside : next ≤ E.code.length) (position : s.opcodePosition < next)
    (open_ : s.conditions.length ≤ s.opcodePosition)
    (few : s.stack.length + s.altStack.length ≤ 1000) (counted : s.opCount ≤ 201)
    (site : EvalSite fs E (evalEntry + 533) u) (value : u.regs 0 = 1)
    (opcode : readLE u.mem (E.sp + 180#64) 4 = word t.opcode.toNat)
    (runs : OpcodeRuns cost t.opcode)
    (numbers : Script.Interpreter.step c t next s ≠ .error .invalidNumber)
    (done : Stepped p H lib post S base start fs E mine k next
      (Script.Interpreter.step c t next s)) : Served p lib post u := by
  have fixed := around.fixed
  have old : c.sigVersion.isPreTapscript = true := by
    rcases around.spend.ecdsa with eq | eq <;> rw [eq] <;> rfl
  have linked := fixed.linked.work fixed.ses h.stage.work
  have room := fixed.frame.room fixed.ses (by decide)
  have write := err_write fixed
  have byte : t.opcode.toNat < 256 := t.opcode.toNat_lt
  have small : L.last.length < 2 ^ 32 := by
    have := h.stage.payload.fits; have := h.stage.payload.small; omega
  have length := fixed.small
  have size := congrArg List.length payload
  have cell (o : Word) (i : Nat) (w : Word) (mem : (o, i, w) ∈ (E.during s L).cells) :
      readLE u.mem (E.sp + o) i = w := h.stage.cells _ mem
  have errAt := cell 152#64 8 E.err (by simp [EvalCall.cells, EvalCall.during])
  have alt := cell 320#64 8 L.altOut (by simp [EvalCall.cells, EvalCall.during])
  have altEnd := cell 328#64 8 (L.altOut + word (24 * L.altRows.length))
    (by simp [EvalCall.cells, EvalCall.during])
  have versionAt := cell 168#64 4 E.version (by simp [EvalCall.cells, EvalCall.during])
  have enabled := cell 112#64 4 (E.during s L).closed (by simp [EvalCall.cells])
  have minimal := cell 68#64 4 0 (by simp [EvalCall.cells])
  have begin_ := h.stage.payload.first
  have stop := h.stage.payload.last
  rw [BitVec.add_assoc] at stop
  have test := during_test (E := E) (s := s) (L := L) (by omega)
  rw [step_eq old counted] at done numbers
  obtain ⟨pc, q, f, m, fsV⟩ := u
  obtain ⟨pcE, top, frame, script, tls, df⟩ := site
  dsimp only at *
  subst pcE tls
  by_cases long : 520 < t.data.length
  · rw [ite_eq_left long] at done numbers
    obtain ⟨-, v, path, failed⟩ := tokenLong (f := f) (fs := fsV) linked room top frame value
      begin_ stop (payload ▸ long) small errAt alt altEnd fixed.errSome write
    exact .code path (Between.failed fixed h done (script ▸ failed) (path.direction.trans df))
  rw [ite_eq_right long] at done numbers
  -- the handler and what follows it
  have handler {s1 : ExecState} {v : State}
      (path : CheckedTrace p ⟨evalEntry + 533, q, f, m, fsV⟩ v)
      (h1 : Between H S base start E mine (k + cost) v.mem s1 L)
      (same : s1 = { s with opCount := countAfter t.opcode s.opCount })
      (counted1 : s1.opCount ≤ 201) (enabled1 : (Opcode.ofByte t.opcode).isDisabled = false)
      (reached : Reached t.opcode s)
      (site1 : EvalSite fsV E (target t.opcode) v) (code : v.regs 6 = word t.opcode.toNat)
      (one : v.regs 13 = 1) (slot : readLE v.mem (E.sp + 180#64) 4 = word t.opcode.toNat)
      (numbers : (handle c t.opcode t.data next s1).bind checkStackSize ≠ .error .invalidNumber)
      (rest : Stepped p H lib post S base start fsV E mine k next
        ((handle c t.opcode t.data next s1).bind checkStackSize)) :
      Served p lib post ⟨evalEntry + 533, q, f, m, fsV⟩ := by
    subst same
    refine .code path (runs around ⟨exec, h1, payload, not_lt.mp long, cursor, inside, position,
      open_, reached, enabled1, few, counted1, site1, code, one, slot⟩
      (fun bad => numbers (by rw [bad]; rfl))
      (Stepped.handled fixed exec cursor inside (fun s' done => ?_) rest))
    exact lt_of_eq_of_lt (Spend.handle_position done) position
  -- a skipped opcode
  have skipped {s1 : ExecState} (at_ : s1.opcodePosition = s.opcodePosition)
      (rest : Stepped p H lib post S base start fsV E mine k next (checkStackSize s1)) :
      Handled p H lib post S base start fsV E mine k (.ok s1) :=
    Stepped.handled (r := .ok s1) fixed exec cursor inside
      (fun s' eq => by cases eq; exact at_.symm ▸ position) rest
  by_cases low : t.opcode.toNat ≤ 0x60
  · have same : countAfter t.opcode s.opCount = s.opCount := ite_eq_right (by omega)
    have on : (Opcode.ofByte t.opcode).isDisabled = false := by
      rw [Bool.eq_false_iff, ne_eq, Opcode.ofByte_isDisabled]
      intro mem
      have : ∀ n ∈ Opcode.disabledBytes, 0x60 < n := by decide
      have := this _ mem
      omega
    rw [same, ite_eq_right (by omega), on, ite_eq_right Bool.false_ne_true] at done numbers
    obtain ⟨-, ⟨pc1, q1, f1, m1, fs1⟩, path, pcE, tls1, top1, frame1, script1, one1, code1,
      same1⟩ := tokenUncounted (f := f) (fs := fsV) linked room top frame value begin_ stop
        (by omega) opcode low versionAt around.spend.versions enabled test
    have df1 := path.direction.trans df
    dsimp only at pcE tls1 top1 frame1 script1 one1 code1 same1
    subst tls1 same1
    cases live : s.conditions.all id with
    | true =>
      rw [ite_eq_left (show Reached t.opcode s from .inl live)] at done numbers
      rw [live, ite_eq_left rfl] at pcE
      subst pcE
      obtain ⟨-, v, more, pcV, tlsV, kept, memV⟩ := jumpUncounted (f := f1) (fs := fs1) linked room
        (around.services.dispatch h.stage.work) around.services.tableRead frame1 code1 low minimal
      exact handler (path.trans more) (memV.symm ▸ h) (by rw [same]) counted on (.inl live)
        ⟨pcV, (kept 4 (by decide) (by decide) (by decide) (by decide)).trans top1,
          (kept 5 (by decide) (by decide) (by decide) (by decide)).trans frame1,
          (kept 12 (by decide) (by decide) (by decide) (by decide)).trans (script1.trans script),
          tlsV, more.direction.trans df1⟩
        ((kept 6 (by decide) (by decide) (by decide) (by decide)).trans code1)
        ((kept 13 (by decide) (by decide) (by decide) (by decide)).trans one1) (memV.symm ▸ opcode)
        numbers done
    | false =>
      have closed : ¬Reached t.opcode s := by
        rintro (yes | cond)
        · rw [live] at yes
          cases yes
        · have := (Opcode.ofByte_isConditional _).mp cond
          omega
      rw [ite_eq_right closed] at done numbers
      rw [live, ite_eq_right Bool.false_ne_true] at pcE
      subst pcE
      exact .code path (Handled.going fixed h.fewer ⟨rfl, top1, frame1, script1.trans script, rfl,
        df1⟩ (skipped rfl done))
  have same : countAfter t.opcode s.opCount = s.opCount + 1 := ite_eq_left (by omega)
  rw [same] at done numbers
  obtain ⟨-, ⟨pc1, q1, f1, m1, fs1⟩, path, pcE, tls1, top1, frame1, script1, one1, code1, same1⟩ :=
    tokenCounted (f := f) (fs := fsV) linked room top frame value begin_ stop (by omega) opcode
      (by omega) byte versionAt around.spend.versions h.stage.count
  have df1 := path.direction.trans df
  dsimp only at pcE tls1 top1 frame1 script1 one1 code1 same1
  subst pcE tls1
  have keep : Changes (spots E.sp [(100#64, 4)] ++ []) m m1 := by
    rw [same1, List.append_nil]
    spot_changes
  have skip (o : Word) (i : Nat) (far : ∀ a ∈ [((100#64 : Word), 4)], SlotsApart a (o, i)) :
      readLE m1 (E.sp + o) i = readLE m (E.sp + o) i :=
    keep.read (Clear.apart (r := (E.sp + o, i)) fun q mem =>
      spots_apart (zs := [(o, i)])
        (fun a mem z mem' => List.mem_singleton.mp mem' ▸ far a mem) q (by simpa using mem) _
        (by simp [spots]))
  have count : readLE m1 (E.sp + 100#64) 4 = word (s.opCount + 1) := by
    rw [same1, StackReads.four]
    exact Counts.low (by omega)
  have h1 : Between H S base start E mine (k + cost) m1 { s with opCount := s.opCount + 1 } L :=
    h.frame fixed exec keep (by decide) (by decide) (by simp)
      ((skip _ _ (by decide)).trans (cell 88#64 8 (E.during s L).codeStart
        (by simp [EvalCall.cells])))
      ((skip _ _ (by decide)).trans (cell 96#64 4 (E.during s L).depth (by simp [EvalCall.cells])))
      count
      ((skip _ _ (by decide)).trans (cell 108#64 4 (word s.opcodePosition)
        (by simp [EvalCall.cells, EvalCall.during])))
      ((skip _ _ (by decide)).trans enabled) rfl rfl h.within
  have linked1 := fixed.linked.work fixed.ses h1.stage.work
  have table1 := around.services.dispatch h1.stage.work
  have opcode1 := (skip 180#64 4 (by decide)).trans opcode
  have err1 := (skip 152#64 8 (by decide)).trans errAt
  have first1 := (skip 320#64 8 (by decide)).trans alt
  have last1 := (skip 328#64 8 (by decide)).trans altEnd
  have enabled1 := (skip 112#64 4 (by decide)).trans enabled
  by_cases many : 201 < s.opCount + 1
  · rw [ite_eq_left many] at done numbers
    have full : readLE m1 (E.sp + 100#64) 4 = 202#64 := by
      rw [count, show s.opCount = 201 by omega]
    obtain ⟨-, v, more, failed⟩ := tokenMany (f := f1) (fs := fs1) linked1 room top1 frame1 full
      err1 first1 last1 fixed.errSome write
    exact .code (path.trans more) (Between.failed fixed h1 done ((script1.trans script) ▸ failed)
      (more.direction.trans df1))
  rw [ite_eq_right many] at done numbers
  by_cases off : t.opcode.toNat ∈ Opcode.disabledBytes
  · rw [ite_eq_left ((Opcode.ofByte_isDisabled _).mpr off)] at done numbers
    obtain ⟨-, v, more, failed⟩ := jumpDisabled (f := f1) (fs := fs1) linked1 room top1 frame1 code1
      byte off count (by omega) err1 first1 last1 fixed.errSome write
    exact .code (path.trans more) (Between.failed fixed h1 done ((script1.trans script) ▸ failed)
      (more.direction.trans df1))
  have on : (Opcode.ofByte t.opcode).isDisabled = false := by
    rw [Bool.eq_false_iff, ne_eq, Opcode.ofByte_isDisabled]
    exact off
  rw [on, ite_eq_right Bool.false_ne_true] at done numbers
  -- the handler after a jump that changes only scratch registers
  have jumped (reached : Reached t.opcode s) (jump : CheckedArrives p ⟨evalEntry + 1008, q1, f1, m1,
      fs1⟩ (Moved q1 m1 fs1 (target t.opcode))) :
      Served p lib post ⟨evalEntry + 533, q, f, m, fs1⟩ := by
    rw [ite_eq_left reached] at done numbers
    obtain ⟨-, v, more, pcV, tlsV, kept, memV⟩ := jump
    exact handler (path.trans more) (memV.symm ▸ h1) (by rw [same]) (by dsimp only; omega) on
      reached
      ⟨pcV, (kept 4 (by decide) (by decide) (by decide)).trans top1,
        (kept 5 (by decide) (by decide) (by decide)).trans frame1,
        (kept 12 (by decide) (by decide) (by decide)).trans (script1.trans script), tlsV,
        more.direction.trans df1⟩
      ((kept 6 (by decide) (by decide) (by decide)).trans code1)
      ((kept 13 (by decide) (by decide) (by decide)).trans one1) (memV.symm ▸ opcode1) numbers
      done
  cases live : s.conditions.all id with
  | true =>
    exact jumped (.inl live) (jumpLive linked1 room table1 around.services.tableRead frame1 code1
      byte (by omega) off count (by omega) (enabled1.trans (EvalCall.during_closed live)))
  | false =>
    rw [live] at test
    by_cases cond : 0x63 ≤ t.opcode.toNat ∧ t.opcode.toNat ≤ 0x68
    · exact jumped (.inr ((Opcode.ofByte_isConditional _).mpr cond)) (jumpConditional linked1 room
        table1 around.services.tableRead frame1 code1 cond count (by omega) enabled1 test)
    have closed : ¬Reached t.opcode s := by
      rintro (yes | yes)
      · rw [live] at yes
        cases yes
      · exact cond ((Opcode.ofByte_isConditional _).mp yes)
    rw [ite_eq_right closed] at done numbers
    by_cases separator : t.opcode.toNat = 0xab
    · have flags := (cell 104#64 4 E.flags (by simp [EvalCall.cells, EvalCall.during])).trans
        around.spend.flagsArg
      obtain ⟨-, v, more, pcV, tlsV, topV, frameV, scriptV, r13, r15, memV⟩ := jumpSeparator
        (f := f1) (fs := fs1) linked1 room frame1 (separator ▸ code1) count (by omega) enabled1 test
        (by rw [skip 104#64 4 (by decide), flags]; exact (Eval.Consensus.masks c.flags).1) first1
        last1
      exact .code (path.trans more) (Handled.loaded fixed (memV.symm ▸ h1.fewer) ⟨pcV,
        topV.trans top1, frameV.trans frame1, scriptV.trans (script1.trans script), tlsV,
        more.direction.trans df1⟩ r13 r15
        (skipped (s1 := { s with opCount := s.opCount + 1 }) rfl done))
    · obtain ⟨-, v, more, pcV, tlsV, kept, memV⟩ := jumpSkipped (f := f1) (fs := fs1) linked1 room
        frame1 code1 byte cond off separator count (by omega) enabled1 test
      exact .code (path.trans more) (Handled.going fixed (memV.symm ▸ h1.fewer) ⟨pcV,
        (kept 4 (by decide) (by decide) (by decide)).trans top1,
        (kept 5 (by decide) (by decide) (by decide)).trans frame1,
        (kept 12 (by decide) (by decide) (by decide)).trans (script1.trans script), tlsV,
        more.direction.trans df1⟩
        (skipped (s1 := { s with opCount := s.opCount + 1 }) rfl done))

end BtcLean.Impl.ISA.X86.Interpreter
