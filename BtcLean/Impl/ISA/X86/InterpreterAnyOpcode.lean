import BtcLean.Impl.ISA.X86.InterpreterClosedWord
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
open BtcLean.Impl.ISA.Spend (countAfter countIn_old countIn_tap Reached handle step_any)
open BtcLean.Impl.ISA.X86.CheckSig
open BtcLean.Script (ConditionStack Context ExecState Opcode SigVersion CheckContext Token)
open BtcLean.Script.Interpreter (checkStackSize)
open BtcLean.Secp256k1 (Point)
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start : Memory} {fs table tx cache : Word} {E : EvalCall} {ctx : CheckContext}
  {c : Context} {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64}
  {mine : List (Word × Nat)} {k cost next pos : Nat} {s : ExecState} {L : Layout} {u : State}
  {post : State → Prop} {t : Token} {op : UInt8} {data : List UInt8} {long : Prop}

/-- The loop reads the token at the cursor. -/
theorem Between.token (fixed : EvalFixed p H lib S base start fs E) (exec : EvalExec S E)
    (h : Between H S base start E mine
      (k + units (Output.payload (E.code.drop pos)).length) u.mem s L)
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
    (h.resume fixed exec h.items stage)

/-- The slot for the first false conditional says if the branch runs. -/
private theorem during_test (small : s.conditions.length ≤ 4000000) :
    noneClosed (E.during s L).closed = s.conditions.all id := noneClosed_closedWord small

open Classical in
/-- After the count the step has the result of the reference. The state `s`
contains the new count. A tapscript comes here with every opcode. -/
private theorem afterCount
    (around : EvalAround p H lib S base start fs E table tx cache ctx c encode pair)
    (exec : EvalExec S E)
    (h : Between H S base start E mine (k + (cost + wide L.rows.length)) u.mem s L)
    (payload : L.last = data) (short : data.length ≤ 520) (cursor : E.cursor = E.data + word next)
    (inside : next ≤ E.code.length) (position : s.opcodePosition < next)
    (open_ : s.conditions.length ≤ s.opcodePosition)
    (few : s.stack.length + s.altStack.length ≤ 4000000)
    (side : s.altStack.length ≤ 1000) (counted : s.opCount ≤ 201)
    (budget : E.version = 3#64 → 0 ≤ s.validationWeight ∧ s.validationWeight < 2 ^ 63)
    (site : EvalSite fs E (evalEntry + 589) u) (code : u.regs 6 = word op.toNat)
    (one : u.regs 13 = 1) (opcode : readLE u.mem (E.sp + 180#64) 4 = word op.toNat)
    (runs : OpcodeRunIf long p H lib S base start fs E c mine cost op)
    (numbers : (if (Opcode.ofByte op).isDisabled = true then .error .disabledOpcode
      else if Reached op s then (handle c op data next s).bind checkStackSize
      else checkStackSize s) = .error .invalidNumber → long)
    (done : Stepped p H lib post S base start fs E mine k next
      (if (Opcode.ofByte op).isDisabled = true then .error .disabledOpcode
        else if Reached op s then (handle c op data next s).bind checkStackSize
        else checkStackSize s)) : Served p lib post u := by
  have fixed := around.fixed
  have linked := fixed.linked.work fixed.ses h.stage.work
  have room := fixed.frame.room fixed.ses (by decide)
  have write := err_write fixed
  have byte : op.toNat < 256 := op.toNat_lt
  have length := fixed.fits
  have cell (o : Word) (i : Nat) (w : Word) (mem : (o, i, w) ∈ (E.during s L).cells) :
      readLE u.mem (E.sp + o) i = w := h.stage.cells _ mem
  have errAt := cell 152#64 8 E.err (by simp [EvalCall.cells, EvalCall.during])
  have alt := cell 320#64 8 L.altOut (by simp [EvalCall.cells, EvalCall.during])
  have altEnd := cell 328#64 8 (L.altOut + word (24 * L.altRows.length))
    (by simp [EvalCall.cells, EvalCall.during])
  have enabled := cell 112#64 4 (E.during s L).closed (by simp [EvalCall.cells])
  have minimal := cell 68#64 4 0 (by simp [EvalCall.cells])
  have flags := (cell 104#64 4 E.flags (by simp [EvalCall.cells, EvalCall.during])).trans
    around.flagsArg
  have test := during_test (E := E) (s := s) (L := L) (by omega)
  have table := around.services.dispatch h.stage.work
  obtain ⟨pc, q, f, m, fsV⟩ := u
  obtain ⟨pcE, top, frame, script, tls, df⟩ := site
  dsimp only at *
  subst pcE tls
  by_cases off : op.toNat ∈ Opcode.disabledBytes
  · rw [ite_eq_left ((Opcode.ofByte_isDisabled _).mpr off)] at done
    obtain ⟨-, v, path, failed⟩ := jumpDisabled (f := f) (fs := fsV) linked room top frame code
      byte off errAt alt altEnd fixed.errSome write
    exact .code path (Between.failed fixed exec h done (script ▸ failed) (path.direction.trans df))
  have on : (Opcode.ofByte op).isDisabled = false := by
    rw [Bool.eq_false_iff, ne_eq, Opcode.ofByte_isDisabled]
    exact off
  rw [on, ite_eq_right Bool.false_ne_true] at done numbers
  -- the handler after a jump that changes only scratch registers
  have jumped (reached : Reached op s) (jump : CheckedArrives p ⟨evalEntry + 589, q, f, m, fsV⟩
      (fun t => t.pc = target op ∧ t.fsBase = fsV ∧
        (∀ i : Nat, i ≠ 0 → i ≠ 2 → i ≠ 7 → i ≠ 14 → t.regs i = q i) ∧ t.mem = m)) :
      Served p lib post ⟨evalEntry + 589, q, f, m, fsV⟩ := by
    rw [ite_eq_left reached] at done numbers
    obtain ⟨-, v, path, pcV, tlsV, kept, memV⟩ := jump
    have r4 := (kept 4 (by decide) (by decide) (by decide) (by decide)).trans top
    have r5 := (kept 5 (by decide) (by decide) (by decide) (by decide)).trans frame
    have r6 := (kept 6 (by decide) (by decide) (by decide) (by decide)).trans code
    have r12 := (kept 12 (by decide) (by decide) (by decide) (by decide)).trans script
    have r13 := (kept 13 (by decide) (by decide) (by decide) (by decide)).trans one
    refine .code path (runs ⟨exec, memV.symm ▸ h, payload, short, cursor, inside, position,
      open_, reached, on, few, side, counted, budget,
      ⟨pcV, r4, r5, r12, tlsV, path.direction.trans df⟩, r6, r13, memV.symm ▸ opcode⟩
      (fun bad => numbers (by rw [bad]; rfl))
      (Stepped.handled fixed exec cursor inside (fun s' done => ?_) done))
    exact lt_of_eq_of_lt (Spend.handle_position done) position
  -- a skipped opcode
  have skipped (rest : Stepped p H lib post S base start fsV E mine k next (checkStackSize s)) :
      Handled p H lib post S base start fsV E mine k (.ok s) :=
    Stepped.handled (r := .ok s) fixed exec cursor inside
      (fun s' eq => by cases eq; exact position) rest
  cases live : s.conditions.all id with
  | true =>
    exact jumped (.inl live) (jumpLive linked room table around.services.tableRead frame code byte
      minimal off (enabled.trans (EvalCall.during_closed live)))
  | false =>
    rw [live] at test
    by_cases cond : 0x63 ≤ op.toNat ∧ op.toNat ≤ 0x68
    · obtain ⟨safe, t, path, pc, tls, kept, same⟩ := jumpConditional (f := f) (fs := fsV) linked
        room table around.services.tableRead frame code cond enabled test
      exact jumped (.inr ((Opcode.ofByte_isConditional _).mpr cond))
        ⟨safe, t, path, pc, tls, fun i h0 h2 _ h14 => kept i h0 h2 h14, same⟩
    have closed : ¬Reached op s := by
      rintro (yes | yes)
      · rw [live] at yes
        cases yes
      · exact cond ((Opcode.ofByte_isConditional _).mp yes)
    rw [ite_eq_right closed] at done numbers
    by_cases separator : op.toNat = 0xab
    · obtain ⟨-, v, path, pcV, tlsV, topV, frameV, scriptV, r13, r15, memV⟩ := jumpSeparator
        (f := f) (fs := fsV) linked room frame (separator ▸ code) enabled test
        (by rw [flags]; exact (Eval.Consensus.masks c.flags).1) alt altEnd
      exact .code path (Handled.loaded fixed (memV.symm ▸ h.fewer) ⟨pcV, topV.trans top,
        frameV.trans frame, scriptV.trans script, tlsV, path.direction.trans df⟩ r13 r15
        (skipped done))
    · obtain ⟨-, v, path, pcV, tlsV, kept, memV⟩ := jumpSkipped (f := f) (fs := fsV) linked room
        frame code byte cond off separator enabled test
      exact .code path (Handled.going fixed (memV.symm ▸ h.fewer) ⟨pcV,
        (kept 4 (by decide) (by decide) (by decide)).trans top,
        (kept 5 (by decide) (by decide) (by decide)).trans frame,
        (kept 12 (by decide) (by decide) (by decide)).trans script, tlsV,
        path.direction.trans df⟩ (skipped done))

/-- After the reader the step has the result of the reference. -/
theorem anyOpcode (around : EvalAround p H lib S base start fs E table tx cache ctx c encode pair)
    (exec : EvalExec S E)
    (h : Between H S base start E mine (k + (cost + wide L.rows.length)) u.mem s L)
    (payload : L.last = t.data) (cursor : E.cursor = E.data + word next)
    (inside : next ≤ E.code.length) (position : s.opcodePosition < next)
    (open_ : s.conditions.length ≤ s.opcodePosition)
    (few : s.stack.length + s.altStack.length ≤ 4000000)
    (side : s.altStack.length ≤ 1000) (counted : s.opCount ≤ 201)
    (budget : E.version = 3#64 → 0 ≤ s.validationWeight ∧ s.validationWeight < 2 ^ 63)
    (site : EvalSite fs E (evalEntry + 533) u) (value : u.regs 0 = 1)
    (opcode : readLE u.mem (E.sp + 180#64) 4 = word t.opcode.toNat)
    (runs : OpcodeRunIf long p H lib S base start fs E c mine cost t.opcode)
    (numbers : Script.Interpreter.step c t next s = .error .invalidNumber → long)
    (done : Stepped p H lib post S base start fs E mine k next
      (Script.Interpreter.step c t next s)) : Served p lib post u := by
  have fixed := around.fixed
  have linked := fixed.linked.work fixed.ses h.stage.work
  have room := fixed.frame.room fixed.ses (by decide)
  have write := err_write fixed
  have byte : t.opcode.toNat < 256 := t.opcode.toNat_lt
  have small : L.last.length < 2 ^ 32 := by
    have := h.stage.payload.fits; have := h.stage.payload.small; omega
  have length := fixed.fits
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
  rw [step_any counted] at done numbers
  have whole := site
  obtain ⟨pc, q, f, m, fsV⟩ := u
  obtain ⟨pcE, top, frame, script, tls, df⟩ := site
  dsimp only at *
  subst pcE tls
  by_cases long : 520 < t.data.length
  · rw [ite_eq_left long] at done
    obtain ⟨-, v, path, failed⟩ := tokenLong (f := f) (fs := fsV) linked room top frame value
      begin_ stop (payload ▸ long) small errAt alt altEnd fixed.errSome write
    exact .code path (Between.failed fixed exec h done (script ▸ failed) (path.direction.trans df))
  rw [ite_eq_right long] at done numbers
  by_cases tap : c.sigVersion = .tapscript
  · -- a tapscript counts no opcode
    rw [countIn_tap tap, ite_eq_right (by omega)] at done numbers
    obtain ⟨-, v, path, pcV, tlsV, topV, frameV, scriptV, oneV, codeV, same⟩ := tokenTap (f := f)
      (fs := fsV) linked room top frame value begin_ stop (by omega) opcode
      t.opcode.toNat_lt (versionAt.trans (around.tap.mpr tap))
    exact .code path (afterCount around exec (same.symm ▸ h) payload (not_lt.mp long) cursor inside
      position open_ few side counted budget ⟨pcV, topV, frameV, scriptV.trans script, tlsV,
        path.direction.trans df⟩ codeV oneV (same.symm ▸ opcode) runs numbers done)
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
    obtain ⟨-, ⟨pc1, q1, f1, m1, fs1⟩, path, pcE, tls1, top1, frame1, script1, one1, code1,
      same1⟩ := tokenUncounted (f := f) (fs := fsV) linked room top frame value begin_ stop
        (by omega) opcode low versionAt versions enabled test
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
      refine .code (path.trans more) (runs ⟨exec, memV.symm ▸ h, payload, not_lt.mp long, cursor,
        inside, position, open_, .inl live, on, few, side, counted, budget,
        ⟨pcV, (kept 4 (by decide) (by decide) (by decide) (by decide)).trans top1,
          (kept 5 (by decide) (by decide) (by decide) (by decide)).trans frame1,
          (kept 12 (by decide) (by decide) (by decide) (by decide)).trans (script1.trans script),
          tlsV, more.direction.trans df1⟩,
        (kept 6 (by decide) (by decide) (by decide) (by decide)).trans code1,
        (kept 13 (by decide) (by decide) (by decide) (by decide)).trans one1, memV.symm ▸ opcode⟩
        (fun bad => numbers (by rw [bad]; rfl))
        (Stepped.handled fixed exec cursor inside (fun s' done => ?_) done))
      exact lt_of_eq_of_lt (Spend.handle_position done) position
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
        df1⟩ (Stepped.handled (r := .ok s) fixed exec cursor inside
          (fun s' eq => by cases eq; exact position) done))
  have same : countAfter t.opcode s.opCount = s.opCount + 1 := ite_eq_left (by omega)
  rw [same] at done numbers
  obtain ⟨-, ⟨pc1, q1, f1, m1, fs1⟩, path, pcE, tls1, top1, frame1, script1, one1, code1, same1⟩ :=
    tokenCounted (f := f) (fs := fsV) linked room top frame value begin_ stop (by omega) opcode
      (by omega) byte versionAt versions h.stage.count
  have df1 := path.direction.trans df
  dsimp only at pcE tls1 top1 frame1 script1 one1 code1 same1
  subst pcE tls1
  have keep : Changes (spots E.sp [(100#64, 4)]) m m1 := by
    rw [same1]
    spot_changes
  have skip (o : Word) (i : Nat) (far : ∀ a ∈ [((100#64 : Word), 4)], SlotsApart a (o, i)) :
      readLE m1 (E.sp + o) i = readLE m (E.sp + o) i :=
    keep.read (Clear.apart (r := (E.sp + o, i)) fun q mem =>
      spots_apart (zs := [(o, i)])
        (fun a mem z mem' => List.mem_singleton.mp mem' ▸ far a mem) q mem _ (by simp [spots]))
  have count : readLE m1 (E.sp + 100#64) 4 = word (s.opCount + 1) := by
    rw [same1, StackReads.four]
    exact Counts.low (by omega)
  have h1 : Between H S base start E mine (k + (cost + wide L.rows.length)) m1
      { s with opCount := s.opCount + 1 } L :=
    h.vars fixed exec keep (by decide) (by decide)
      ((skip _ _ (by decide)).trans (cell 88#64 8 (E.during s L).codeStart
        (by simp [EvalCall.cells])))
      ((skip _ _ (by decide)).trans (cell 96#64 4 (E.during s L).depth (by simp [EvalCall.cells])))
      count
      ((skip _ _ (by decide)).trans (cell 108#64 4 (word s.opcodePosition)
        (by simp [EvalCall.cells, EvalCall.during])))
      ((skip _ _ (by decide)).trans enabled) rfl rfl rfl rfl
  have linked1 := fixed.linked.work fixed.ses h1.stage.work
  by_cases many : 201 < s.opCount + 1
  · rw [ite_eq_left many] at done
    have full : readLE m1 (E.sp + 100#64) 4 = 202#64 := by
      rw [count, show s.opCount = 201 by omega]
    obtain ⟨-, v, more, failed⟩ := tokenMany (f := f1) (fs := fs1) linked1 room top1 frame1 full
      ((skip 152#64 8 (by decide)).trans errAt) ((skip 320#64 8 (by decide)).trans alt)
      ((skip 328#64 8 (by decide)).trans altEnd) fixed.errSome write
    exact .code (path.trans more) (Between.failed fixed exec h1 done
      ((script1.trans script) ▸ failed) (more.direction.trans df1))
  rw [ite_eq_right many] at done numbers
  obtain ⟨-, v, more, pcV, tlsV, kept, memV⟩ := counting (f := f1) (fs := fs1) linked1 room frame1
    count (by omega)
  exact .code (path.trans more) (afterCount (s := { s with opCount := s.opCount + 1 }) around exec
    (memV.symm ▸ h1) payload (not_lt.mp long) cursor inside position open_ few side (not_lt.mp many)
    budget
    ⟨pcV, (kept 4 (by decide) (by decide) (by decide)).trans top1,
      (kept 5 (by decide) (by decide) (by decide)).trans frame1,
      (kept 12 (by decide) (by decide) (by decide)).trans (script1.trans script), tlsV,
      more.direction.trans df1⟩
    ((kept 6 (by decide) (by decide) (by decide)).trans code1)
    ((kept 13 (by decide) (by decide) (by decide)).trans one1)
    (memV.symm ▸ (skip 180#64 4 (by decide)).trans opcode) runs numbers done)

end BtcLean.Impl.ISA.X86.Interpreter
