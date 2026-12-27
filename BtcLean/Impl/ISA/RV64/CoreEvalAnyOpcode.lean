import BtcLean.Impl.ISA.RV64.CoreEvalClosed
import BtcLean.Impl.ISA.RV64.CoreEvalDispatch
import BtcLean.Impl.ISA.RV64.CoreEvalSeparator

/-!
  # One step for any opcode on RV64

  The reader has returned a token. The loop now sorts out long payloads, too
  many opcodes, disabled opcodes and opcodes in a branch that does not run.
  A tapscript has no limit for the number of opcodes.
  What remains is the handler, which has its own proof.

  Checked claims:
  * `Between.token`: the reader keeps the whole state and stores the payload.
  * `anyOpcode`: from the return of the reader on, the step has the result
    of the reference for each of the 256 opcodes if its handler has.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Spend (countAfter countIn_old countIn_tap Reached handle step_any)
open BtcLean.Script (ConditionStack Context ExecState Opcode SigVersion CheckContext Token)
open BtcLean.Script.Interpreter (checkStackSize)
open BtcLean.Secp256k1 (Point)
open CoreSpend
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start : Memory} {cell table tx cache : Word} {E : EvalCall} {ctx : CheckContext}
  {c : Context} {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64}
  {mine : List (Word × Nat)} {k cost next pos : Nat} {s : ExecState} {L : Layout} {u : State}
  {post : State → Prop} {t : Token} {op : UInt8} {data : List UInt8} {long : Prop}

/-- The loop reads the token at the cursor. -/
theorem Between.token (fixed : EvalFixed p H lib S base start cell E) (exec : EvalExec S E)
    (h : Between H S base start E mine
      (k + units (Output.payload (E.code.drop pos)).length) u.mem s L)
    (site : EvalSite (E.during s L) (evalEntry + 372) u)
    (cursor : E.cursor = E.data + word pos) (inside : pos ≤ E.code.length)
    (next : ∀ v new cap z,
      EvalSite ((E.at_ z).during s (L.main new cap (Output.payload (E.code.drop pos)) L.out L.cap
        L.rows)) (evalEntry + 400) v →
      ReadResult (E.code.drop pos) (E.data + word pos) z (readLE v.mem (E.sp + 204#64) 4)
        (v.regs 10) →
      Between H S base start (E.at_ z) mine k v.mem s
        (L.main new cap (Output.payload (E.code.drop pos)) L.out L.cap L.rows) →
      Served p lib post v) : Served p lib post u := by
  refine Stage.token (E := (E.during s L).owning L.blocks) (h.stage.fixed fixed.during)
    h.stage.restart ⟨site.1, site.2⟩ cursor inside fun v new cap z site' read stage => ?_
  exact next v new cap z ⟨site'.1, site'.2⟩ read (h.resume fixed exec h.items stage)

open Classical in
/-- After the count the step has the result of the reference. The state `s`
contains the new count. A tapscript comes here with every opcode. -/
private theorem afterCount
    (around : EvalAround p H lib S base start cell E table tx cache ctx c encode pair)
    (exec : EvalExec S E)
    (h : Between H S base start E mine (k + (cost + wide L.rows.length)) u.mem s L)
    (payload : L.last = data) (short : data.length ≤ 520) (cursor : E.cursor = E.data + word next)
    (inside : next ≤ E.code.length) (position : s.opcodePosition < next)
    (open_ : s.conditions.length ≤ s.opcodePosition)
    (few : s.stack.length + s.altStack.length ≤ 4000000)
    (side : s.altStack.length ≤ 1000) (counted : s.opCount ≤ 201)
    (budget : E.version = 3#64 → 0 ≤ s.validationWeight ∧ s.validationWeight < 2 ^ 63)
    (site : EvalSite (E.during s L) (evalEntry + 432) u) (code : u.regs 11 = word op.toNat)
    (one : u.regs 8 = 1) (opcode : readLE u.mem (E.sp + 204#64) 4 = word op.toNat)
    (runs : OpcodeRunIf long p H lib S base start E c mine cost op)
    (numbers : (if (Opcode.ofByte op).isDisabled = true then .error .disabledOpcode
      else if Reached op s then (handle c op data next s).bind checkStackSize
      else checkStackSize s) = .error .invalidNumber → long)
    (done : Stepped p H lib post S base start E mine k next
      (if (Opcode.ofByte op).isDisabled = true then .error .disabledOpcode
        else if Reached op s then (handle c op data next s).bind checkStackSize
        else checkStackSize s)) : Served p lib post u := by
  have fixed := around.fixed
  have linked := fixed.linked.work fixed.ses h.stage.work
  have room := fixed.frame.room fixed.ses
  have write := err_write fixed
  have byte : op.toNat < 256 := op.toNat_lt
  have length := fixed.fits
  have cell' (o : Word) (i : Nat) (w : Word) (mem : (o, i, w) ∈ (E.during s L).cells) :
      readLE u.mem (E.sp + o) i = w := h.stage.cells _ mem
  have alt := cell' 336#64 8 L.altOut (by simp [EvalCall.cells, EvalCall.during])
  have altEnd := cell' 344#64 8 (L.altOut + word (24 * L.altRows.length))
    (by simp [EvalCall.cells, EvalCall.during])
  have mask := cell' 64#64 8 18446744073449405968#64 (by simp [EvalCall.cells])
  have minimal := cell' 112#64 8 0 (by simp [EvalCall.cells])
  have test := EvalCall.closed_test (E := E) (s := s) (L := L) (by omega)
  have table' := around.services.dispatch h.stage.work
  have regs := site.hold.all
  have top := regs.1
  have errAt := regs.2.2.2.2.2.1
  have enabled := regs.2.2.2.2.2.2.2.2.2.1
  obtain ⟨pc, q, m⟩ := u
  obtain ⟨pcE, hold⟩ := site
  dsimp only at *
  subst pcE
  by_cases off : op.toNat ∈ Opcode.disabledBytes
  · rw [ite_eq_left ((Opcode.ofByte_isDisabled _).mpr off)] at done
    obtain ⟨v, path, failed⟩ := jumpDisabled linked room top code off mask errAt alt altEnd
      fixed.errSome write
    exact .code path (Between.failed fixed exec h done hold failed)
  have on : (Opcode.ofByte op).isDisabled = false := by
    rw [Bool.eq_false_iff, ne_eq, Opcode.ofByte_isDisabled]
    exact off
  rw [on, ite_eq_right Bool.false_ne_true] at done numbers
  -- the handler after a jump that changes only scratch registers
  have jumped (reached : Reached op s) (jump : CheckedArrives p ⟨evalEntry + 432, q, m⟩
      (Moved q m op.toNat (evalEntry + BitVec.ofNat 64 (handlerPlace op.toNat)))) :
      Served p lib post ⟨evalEntry + 432, q, m⟩ := by
    rw [ite_eq_left reached] at done numbers
    obtain ⟨v, path, pcV, kept, codeV, copy, oneV, memV⟩ := jump
    refine .code path (runs ⟨exec, memV.symm ▸ h, payload, short, cursor, inside, position,
      open_, reached, on, few, side, counted, budget, ⟨pcV, hold.keep kept⟩, codeV, copy, oneV,
      memV.symm ▸ opcode⟩ (fun bad => numbers (by rw [bad]; rfl))
      (Stepped.handled fixed exec cursor inside (fun s' done => ?_) done))
    exact lt_of_eq_of_lt (Spend.handle_position done) position
  -- a skipped opcode
  have skipped (rest : Stepped p H lib post S base start E mine k next (checkStackSize s)) :
      Handled p H lib post S base start E mine k (.ok s) :=
    Stepped.handled (r := .ok s) fixed exec cursor inside
      (fun s' eq => by cases eq; exact position) rest
  by_cases separator : op = 0xab
  · subst separator
    refine Between.separator (data := data) around exec h cursor inside (by omega) (by omega) hold
      code (fun live => ?_) fun live => ?_
    · rw [ite_eq_left (show Reached 0xab s from .inl live)] at done
      exact Stepped.handled fixed exec cursor inside (fun s' done =>
        lt_of_eq_of_lt (Spend.handle_position done) position) done
    · rw [ite_eq_right (show ¬Reached 0xab s from by
        rintro (yes | yes)
        · rw [live] at yes
          cases yes
        · exact absurd yes (by decide))] at done
      exact skipped done
  have other : op.toNat ≠ 171 := fun eq => separator (UInt8.toNat_inj.mp eq)
  cases live : s.conditions.all id with
  | true =>
    exact jumped (.inl live) (jumpLive linked room table' around.services.tableRead top code byte
      off other one (enabled.trans (EvalCall.during_closed live)) minimal mask)
  | false =>
    rw [live] at test
    by_cases cond : 0x63 ≤ op.toNat ∧ op.toNat ≤ 0x68
    · exact jumped (.inr ((Opcode.ofByte_isConditional _).mpr cond)) (jumpConditional linked
        table' around.services.tableRead code cond one enabled test)
    have closed : ¬Reached op s := by
      rintro (yes | yes)
      · rw [live] at yes
        cases yes
      · exact cond ((Opcode.ofByte_isConditional _).mp yes)
    rw [ite_eq_right closed] at done
    obtain ⟨v, path, pcV, kept, memV⟩ := jumpSkipped linked room top code byte cond off other
      enabled test mask
    exact .code path (Handled.going fixed (memV.symm ▸ h.fewer) ⟨pcV, hold.keep kept⟩
      (skipped done))

/-- After the reader the step has the result of the reference. -/
theorem anyOpcode
    (around : EvalAround p H lib S base start cell E table tx cache ctx c encode pair)
    (exec : EvalExec S E)
    (h : Between H S base start E mine (k + (cost + wide L.rows.length)) u.mem s L)
    (payload : L.last = t.data) (cursor : E.cursor = E.data + word next)
    (inside : next ≤ E.code.length) (position : s.opcodePosition < next)
    (open_ : s.conditions.length ≤ s.opcodePosition)
    (few : s.stack.length + s.altStack.length ≤ 4000000)
    (side : s.altStack.length ≤ 1000) (counted : s.opCount ≤ 201)
    (budget : E.version = 3#64 → 0 ≤ s.validationWeight ∧ s.validationWeight < 2 ^ 63)
    (site : EvalSite (E.during s L) (evalEntry + 400) u) (value : u.regs 10 = 1)
    (opcode : readLE u.mem (E.sp + 204#64) 4 = word t.opcode.toNat)
    (runs : OpcodeRunIf long p H lib S base start E c mine cost t.opcode)
    (numbers : Script.Interpreter.step c t next s = .error .invalidNumber → long)
    (done : Stepped p H lib post S base start E mine k next
      (Script.Interpreter.step c t next s)) : Served p lib post u := by
  have fixed := around.fixed
  have linked := fixed.linked.work fixed.ses h.stage.work
  have room := fixed.frame.room fixed.ses
  have write := err_write fixed
  have byte : t.opcode.toNat < 256 := t.opcode.toNat_lt
  have small : L.last.length < 2 ^ 32 := by
    have := h.stage.payload.fits; have := h.stage.payload.small; omega
  have length := fixed.fits
  have size := congrArg List.length payload
  have cell' (o : Word) (i : Nat) (w : Word) (mem : (o, i, w) ∈ (E.during s L).cells) :
      readLE u.mem (E.sp + o) i = w := h.stage.cells _ mem
  have alt := cell' 336#64 8 L.altOut (by simp [EvalCall.cells, EvalCall.during])
  have altEnd := cell' 344#64 8 (L.altOut + word (24 * L.altRows.length))
    (by simp [EvalCall.cells, EvalCall.during])
  have minimal := cell' 112#64 8 0 (by simp [EvalCall.cells])
  have begin_ := h.stage.payload.first
  have stop := h.stage.payload.last
  rw [BitVec.add_assoc] at stop
  have test := EvalCall.closed_test (E := E) (s := s) (L := L) (by omega)
  have regs := site.hold.all
  have top := regs.1
  have errAt := regs.2.2.2.2.2.1
  have version := regs.2.2.2.2.2.2.2.1
  rw [step_any counted] at done numbers
  obtain ⟨pc, q, m⟩ := u
  obtain ⟨pcE, hold⟩ := site
  dsimp only at *
  subst pcE
  by_cases large : 520 < t.data.length
  · rw [ite_eq_left large] at done
    obtain ⟨v, path, failed⟩ := tokenLong linked room top value begin_ stop (payload ▸ large) small
      errAt alt altEnd fixed.errSome write
    exact .code path (Between.failed fixed exec h done hold failed)
  rw [ite_eq_right large] at done numbers
  by_cases tap : c.sigVersion = .tapscript
  · -- a tapscript counts no opcode
    rw [countIn_tap tap, ite_eq_right (by omega)] at done numbers
    obtain ⟨v, path, pcV, kept, codeV, oneV, same⟩ := tokenTap linked room top value begin_ stop
      (by omega) opcode byte (version.trans (around.tap.mpr tap))
    exact .code path (afterCount around exec (same.symm ▸ h) payload (not_lt.mp large) cursor inside
      position open_ few side counted budget ⟨pcV, hold.keep kept⟩ codeV oneV (same.symm ▸ opcode)
      runs numbers done)
  have old : c.sigVersion.isPreTapscript = true := by
    revert tap
    cases c.sigVersion <;> simp [SigVersion.isPreTapscript]
  have versions := (around.spend old).versions
  rw [countIn_old old] at done numbers
  by_cases low : t.opcode.toNat ≤ 0x60
  · have same : countAfter t.opcode s.opCount = s.opCount := ite_eq_right (by omega)
    have on : (Opcode.ofByte t.opcode).isDisabled = false := by
      rw [Bool.eq_false_iff, ne_eq, Opcode.ofByte_isDisabled]
      intro mem
      have : ∀ n ∈ Opcode.disabledBytes, 0x60 < n := by decide
      have := this _ mem
      omega
    rw [same, ite_eq_right (by omega), on, ite_eq_right Bool.false_ne_true] at done numbers
    obtain ⟨⟨pc1, q1, m1⟩, path, pcE, kept1, code1, again1, one1, same1⟩ := tokenUncounted linked
      room top value begin_ stop (by omega) opcode low version versions
    dsimp only at pcE kept1 code1 again1 one1 same1
    subst pcE same1
    have hold1 := hold.keep kept1
    cases live : s.conditions.all id with
    | true =>
      rw [ite_eq_left (show Reached t.opcode s from .inl live)] at done numbers
      obtain ⟨v, more, pcV, kept, codeV, copy, oneV, memV⟩ := jumpUncounted linked room
        (around.services.dispatch h.stage.work) around.services.tableRead hold1.all.1 code1 again1
        low one1 (hold1.all.2.2.2.2.2.2.2.2.2.1.trans (EvalCall.during_closed live)) minimal
      refine .code (path.trans more) (runs ⟨exec, memV.symm ▸ h, payload, not_lt.mp large, cursor,
        inside, position, open_, .inl live, on, few, side, counted, budget, ⟨pcV, hold1.keep kept⟩,
        codeV, copy, oneV, memV.symm ▸ opcode⟩ (fun bad => numbers (by rw [bad]; rfl))
        (Stepped.handled fixed exec cursor inside (fun s' done => ?_) done))
      exact lt_of_eq_of_lt (Spend.handle_position done) position
    | false =>
      have closed : ¬Reached t.opcode s := by
        rintro (yes | cond)
        · rw [live] at yes
          cases yes
        · have := (Opcode.ofByte_isConditional _).mp cond
          omega
      rw [ite_eq_right closed] at done
      obtain ⟨v, more, pcV, kept, memV⟩ := skipUncounted linked
        hold1.all.2.2.2.2.2.2.2.2.2.1 (test.trans live)
      exact .code (path.trans more) (Handled.going fixed (memV.symm ▸ h.fewer)
        ⟨pcV, hold1.keep kept⟩ (Stepped.handled (r := .ok s) fixed exec cursor inside
          (fun s' eq => by cases eq; exact position) done))
  have same : countAfter t.opcode s.opCount = s.opCount + 1 := ite_eq_left (by omega)
  rw [same] at done numbers
  obtain ⟨⟨pc1, q1, m1⟩, path, pcE, kept1, code1, count, one1, same1⟩ :=
    tokenCounted linked room top value begin_ stop (by omega) opcode (by omega) byte version
      versions h.stage.count (by omega)
  dsimp only at pcE kept1 code1 count one1 same1
  subst pcE
  have hold1 := hold.keep kept1
  have regs1 := hold1.all
  have keep : Changes (spots E.sp [(72#64, 8)]) m m1 := by
    rw [same1]
    exact storeLE_changes.mono (by simp [spots])
  have skip (o : Word) (i : Nat) (far : ∀ a ∈ [((72#64 : Word), 8)], SlotsApart a (o, i)) :
      readLE m1 (E.sp + o) i = readLE m (E.sp + o) i :=
    keep.read (Clear.apart (r := (E.sp + o, i)) fun q mem =>
      spots_apart (zs := [(o, i)])
        (fun a mem z mem' => List.mem_singleton.mp mem' ▸ far a mem) q mem _ (by simp [spots]))
  have h1 : Between H S base start E mine (k + (cost + wide L.rows.length)) m1
      { s with opCount := s.opCount + 1 } L :=
    h.vars fixed exec keep (by decide) (by decide)
      ((skip _ _ (by decide)).trans (cell' 48#64 8 (E.during s L).codeStart
        (by simp [EvalCall.cells])))
      ((skip _ _ (by decide)).trans (cell' 96#64 8 (E.during s L).depth (by simp [EvalCall.cells])))
      (by rw [same1, X86.StackReads.eight]) rfl rfl rfl rfl
  have linked1 := fixed.linked.work fixed.ses h1.stage.work
  by_cases many : 201 < s.opCount + 1
  · rw [ite_eq_left many] at done
    have full : q1 14 = 202#64 := by
      rw [count, show s.opCount = 201 by omega]
    obtain ⟨v, more, failed⟩ := tokenMany linked1 room regs1.1 full regs1.2.2.2.2.2.1
      ((skip 336#64 8 (by decide)).trans alt) ((skip 344#64 8 (by decide)).trans altEnd)
      fixed.errSome write
    exact .code (path.trans more) (Between.failed fixed exec h1 done hold1 failed)
  rw [ite_eq_right many] at done numbers
  obtain ⟨v, more, pcV, kept, codeV, oneV, memV⟩ := counting linked1 count (by omega)
  exact .code (path.trans more) (afterCount (s := { s with opCount := s.opCount + 1 }) around exec
    (memV.symm ▸ h1) payload (not_lt.mp large) cursor inside position open_ few side
    (not_lt.mp many) budget ⟨pcV, hold1.keep kept⟩ (codeV.trans code1) (oneV.trans one1)
    (memV.symm ▸ (skip 204#64 4 (by decide)).trans opcode) runs numbers done)

end BtcLean.Impl.ISA.RV64.CoreEval
