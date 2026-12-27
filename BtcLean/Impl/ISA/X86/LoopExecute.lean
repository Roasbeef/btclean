import BtcLean.Impl.ISA.LoopLink
import BtcLean.Impl.ISA.X86.LoopAtDecoded
import BtcLean.Impl.ISA.X86.LoopExecuteBlocks
import BtcLean.Impl.ISA.X86.LoopExecuteErrors
import BtcLean.Impl.ISA.X86.LoopExecuteParts
/-!
  # btcd's executeOpcode on x86-64 for every opcode

  executeOpcode checks an opcode before the dispatcher runs it. The theorem
  takes the contract of the dispatcher as a premise.

  Checked claims:
  * If the dispatcher does what the Script rule says for every opcode, then
    executeOpcode does so, with the limits, the disabled opcodes and the
    branches that do not run.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Segwit (puts puts_changes)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (record word)
open BtcLean.Script (Opcode)

set_option maxRecDepth 65536

/-- The state at the entry of executeOpcode if the stacks have room for the opcode. -/
structure AtExecute (j : Job) (v : Visit) (s : State) : Prop extends AtDecoded j v s where
  /-- The arrays of the two stacks have room for the opcode. -/
  small : Roomy j.pl v.st v.op

variable {j : Job} {v : Visit} {lib : Library} {m mid : Memory} {d : Nat} {s t : State}

/-- The method at its return. The result `post` gets the error and the memory. -/
def Executed (v : Visit) (m : Memory) (post : Word → Memory → Prop) (t : State) : Prop :=
  Runs (readLE m v.a.sp 8) (v.a.sp + 8) v.g t ∧ post (t.regs 0) t.mem

/-- The method after its call of the dispatcher. -/
def Dispatched (j : Job) (v : Visit) (m : Memory) (post : Word → Memory → Prop) (t : State) :
    Prop :=
  Runs (btcdAMD64ExecuteOpcodeBase + word 624) (v.a.sp - word 72) v.g t ∧
    readLE t.mem v.a.sp 8 = readLE m v.a.sp 8 ∧ post (t.regs 0) t.mem ∧ ∃ I, j.extra I t.mem

/-- The results of the method without the dispatcher: an error of a check, or an opcode in a
branch that does not run. -/
def Early (j : Job) (v : Visit) (m : Memory) (err : Word) (heap : Memory) : Prop :=
  After j v m (fetchRule j.ctx v) err heap ∧
    ((∃ e, fetchRule j.ctx v = .error e) ∨ v.st.conditions.all id = false)

/-- An error of the method is the result that the Script rule asks for. -/
theorem _root_.BtcLean.Impl.ISA.Loop.Decoded.refused (h : Decoded j v m) (spent : GoSpent j.H v.a.sp
      (slots v.a.sp :: cells j.pl v.conds v.room j.ctx.sigVersion) 0 m mid)
    (bad : ∃ e, fetchRule j.ctx v = .error e) (done : Refused j.H v.a v.g j.fee mid t) :
    Executed v m (Early j v m) t := by
  obtain ⟨run, error, last⟩ := done
  rw [link_spent h.frame h.area.2 h.holds.owned spent] at run
  refine ⟨run, ?_, .inl bad⟩
  obtain ⟨e, bad⟩ := bad
  rw [bad]
  exact .fails (by simpa using spent.trans (last.wider (fun r mem => by
    obtain rfl := List.mem_singleton.mp mem
    exact .head _) le_rfl)) error

private theorem every {P : UInt8 → Prop} (h : ∀ i : Fin 256, P (UInt8.ofNat i)) (op : UInt8) :
    P op := by
  have := h ⟨op.toNat, op.toNat_lt⟩
  rwa [UInt8.ofNat_toNat] at this

private theorem reserved_bytes (op : UInt8) (kind : op.toNat = 101 ∨ op.toNat = 102) :
    Opcode.ofByte op = .verIf := by
  revert op
  exact every (by decide +kernel)

/-- OP_VERIF and OP_VERNOTIF fail, also in a branch that does not run. -/
theorem fetch_reserved {ctx : BtcLean.Script.Context} (few : v.st.opCount ≤ 201)
    (kind : v.op.toNat = 101 ∨ v.op.toNat = 102) : ∃ e, fetchRule ctx v = .error e := by
  by_cases many : 201 < countWith ctx v.op v.st.opCount
  · exact fetch_many few many
  by_cases long : 520 < v.data.bytes.length
  · exact fetch_long long
  have op := reserved_bytes v.op kind
  refine ⟨.badOpcode, ?_⟩
  rw [fetch_run (by omega) (by omega) (by rw [op]; rfl) (.inr (by rw [op]; rfl))]
  simp only [opcodeRule, op, Script.Interpreter.execute, Script.Interpreter.conditional, ite_self]

/-- What the method needs besides the contract of the dispatcher. -/
abbrev ExecuteReady (j : Job) (lib : Library) (d : Nat) : Prop :=
  (∀ I m, j.extra I m → Executes j.p I m ∧ ErrorCode j.p lib j.H d I m) ∧ d ≤ j.need ∧
    ∀ n ≤ 128, j.H.charge n + j.H.charge 24 ≤ j.fee

private theorem refuses {off : Nat} (ready : ExecuteReady j lib d) (user : Canonical j.p)
    (area : (j.under 80).need ≤ v.a.depth ∧ v.a.top = 48)
    (frame : GoFrame j.p j.H v.a v.g v.I s.mem s.mem) (extra : j.extra v.I s.mem)
    (enough : j.fee ≤ j.H.room s.mem) (canonical : (readLE s.mem v.a.sp 8).toNat < 2 ^ 47)
    (run : Runs (btcdAMD64ExecuteOpcodeBase + word off) (v.a.sp - word 72) v.g s) :
    Refuses j.p lib j.H v.a v.g d j.fee off v.I s := by
  have deep : j.need + 80 ≤ v.a.depth := area.1
  have some' := ready.2.1
  have ⟨code, error⟩ := ready.1 _ _ extra
  exact ⟨run, code.code, error, user, frame, ⟨by omega, area.2.ge⟩, canonical, enough⟩

/-- The dispatcher runs the counted opcode. -/
private theorem dispatched (run : ∀ op, Handles j lib btcdAMD64DispatchOpcodeBase dispatchArgs op)
    (given : Given (j.under 80) (v.counted j.ctx) m) (user : Canonical j.p)
    (enters : Enters btcdAMD64DispatchOpcodeBase (btcdAMD64ExecuteOpcodeBase + word 624)
      (v.a.sp - word 72) v.g m t)
    (pass : dispatchArgs j.pl.vm (record btcdAMD64OpcodesBase v.op) v.data t.regs) :
    Served j.p lib (fun u =>
      Runs (btcdAMD64ExecuteOpcodeBase + word 624) (v.a.sp - word 72) v.g u ∧
        After (j.under 80) (v.counted j.ctx) m (opcodeRule j.ctx v.op v.data.bytes v.next
          (countState j.ctx v.op v.st)) (u.regs 0) u.mem) t := by
  have deep : j.need + 80 ≤ v.a.depth := given.area.1
  have top : v.a.top = 48 := given.area.2
  have down : v.a.sp - word 72 - 8 = v.a.sp - word 80 := BitVec.sub_sub _ _ _
  have writes : Changes [(v.a.sp - word 80, 80), slots v.a.sp] m t.mem := by
    rw [enters.2, down]
    exact .store (off := 0) (List.mem_cons_self) (by decide) (BitVec.add_zero _).symm _ _
  have lower := given.lower (area_writes given.frame.held (show 80 ≤ v.a.depth by omega)
    top.ge writes) rfl
  have link : readLE t.mem (v.a.sp - word 80) 8 = btcdAMD64ExecuteOpcodeBase + word 624 := by
    rw [enters.2, down]
    exact Scan.read_eight _ _ _
  refine (run v.op ((v.counted j.ctx).lower 80) t rfl {
    run := by
      have := enters.1
      rwa [down] at this
    canonical := by
      change (readLE t.mem (v.a.sp - word 80) 8).toNat < _
      rw [link]
      decide
    user := user
    args := pass
    given := lower }).mono fun u ⟨back, done⟩ =>
      ⟨enters.back back, After.raise given (by decide) writes done⟩

/-- What the call of the dispatcher has to do after the checks. -/
def Calls (j : Job) (lib : Library) (v : Visit) (m : Memory) (post : Word → Memory → Prop) : Prop :=
  Poised (j.under 80) (v.counted j.ctx) (countStore (j.under 80) v m) →
    fetchRule j.ctx v = opcodeRule j.ctx v.op v.data.bytes v.next (countState j.ctx v.op v.st) →
    ∀ t, Enters btcdAMD64DispatchOpcodeBase (btcdAMD64ExecuteOpcodeBase + word 624)
        (v.a.sp - word 72) v.g (countStore (j.under 80) v m) t →
      dispatchArgs j.pl.vm (record btcdAMD64OpcodesBase v.op) v.data t.regs →
      Served j.p lib (Dispatched j v m post) t

/-- The method behind its stores. -/
private theorem execute_rest {post : Word → Memory → Prop} (ready : ExecuteReady j lib d)
    (user : Canonical j.p) (h : Decoded (j.under 80) v s.mem)
    (early : ∀ err heap, Early (j.under 80) v s.mem err heap → post err heap)
    (go : Calls j lib v s.mem post)
    (at_ : Runs (btcdAMD64ExecuteOpcodeBase + word 23) (v.a.sp - word 72) v.g s)
    (args : dispatchArgs j.pl.vm (record btcdAMD64OpcodesBase v.op) v.data s.regs)
    (ret : (readLE s.mem v.a.sp 8).toNat < 2 ^ 47) :
    Served j.p lib (Executed v s.mem post) s := by
  have refused {mid : Memory} {t : State} (spent : GoSpent j.H v.a.sp
      (slots v.a.sp :: cells j.pl v.conds v.room j.ctx.sigVersion) 0 s.mem mid)
      (bad : ∃ e, fetchRule j.ctx v = .error e) (done : Refused j.H v.a v.g j.fee mid t) :
      Executed v s.mem post t :=
    have ⟨run, result⟩ := h.refused spent bad done
    ⟨run, early _ _ result⟩
  obtain ⟨_, r, f, m, fs⟩ := s
  obtain ⟨rfl, sp, thread, low, high⟩ := at_
  dsimp only at sp thread low high ret args h early go refused ⊢
  have deep : j.need + 80 ≤ v.a.depth := h.area.1
  have top : v.a.top = 48 := h.area.2
  have fr := h.frame
  have held := fr.held
  have floor := held.deep
  have fee := ready.2.2
  have one := fee 0 (by decide)
  have code := (ready.1 _ _ h.extra).1
  have table := code.dispatch.table
  obtain ⟨vm, rec, ptr, len, cap⟩ := args
  have first := (table.read v.op).field 0 1 (by decide)
  rw [BitVec.add_zero] at first
  have byte : readLE m (record btcdAMD64OpcodesBase v.op) 1 = wide v.op := by
    rw [Btcd.RiscV.readByte, table.value v.op]
    rfl
  refine .block (execute_switch (op := v.op) code user code.code.2.2 code.targets
    (by rw [rec]; exact user.read first) (by rw [rec]; exact byte))
    fun ⟨_, r2, f2, m2, fs2⟩ ⟨pc2, mem2, byte2, regs2⟩ => ?_
  dsimp only at pc2 mem2 byte2 regs2
  subst mem2
  have same2 (k : Nat) (far : k ≠ 2 ∧ k ≠ 8 ∧ k ≠ 9) : r2 k = r k :=
    regs2 k far.1 far.2.1 far.2.2
  have rec2 := (same2 3 (by decide)).trans rec
  have few := h.holds.count.2
  by_cases off : (Opcode.ofByte v.op).isDisabled = true
  · rw [ite_eq_left off] at pc2
    subst pc2
    exact (refuse_disabled (refuses (s := ⟨_, r2, f2, m2, fs2⟩) ready user h.area h.frame h.extra
      h.enough ret
      ⟨rfl, (same2 4 (by decide)).trans sp, (same2 14 (by decide)).trans thread,
        (same2 46 (by decide)).trans low, (same2 47 (by decide)).trans high⟩) rec2 table fee).mono
      fun t done => refused .refl (fetch_disabled few off) done
  rw [ite_eq_right off] at pc2
  subst pc2
  refine .block (execute_checks (j := j.under 80) h user code.code.2.2 code.code.1 byte2
    ((same2 0 (by decide)).trans vm) ((same2 7 (by decide)).trans len))
    fun ⟨_, r3, f3, m3, fs3⟩ ⟨regs3, ends⟩ => ?_
  dsimp only at regs3 ends
  have same3 (k : Nat) (far : k ≠ 2 ∧ k ≠ 8 ∧ k ≠ 9) : r3 k = r k :=
    (regs3 k far.1).trans (same2 k far)
  have rec3 := (same3 3 (by decide)).trans rec
  have at3 (off : Nat) : Runs (btcdAMD64ExecuteOpcodeBase + word off) (v.a.sp - word 72) v.g
      ⟨btcdAMD64ExecuteOpcodeBase + word off, r3, f3, m3, fs3⟩ :=
    ⟨rfl, (same3 4 (by decide)).trans sp, (same3 14 (by decide)).trans thread,
      (same3 46 (by decide)).trans low, (same3 47 (by decide)).trans high⟩
  obtain ⟨spent, frame, extra⟩ := h.marked
  have link := link_spent fr top h.holds.owned spent
  rcases ends with ⟨rfl, rfl, kind⟩ | ⟨rfl, rfl, many⟩ | ⟨rfl, rfl, long⟩ |
    ⟨rfl, rfl, other, least, short⟩
  · exact (refuse_reserved (refuses (s := ⟨_, r3, f3, m3, fs3⟩) ready user h.area
      h.frame h.extra h.enough ret (at3 _)) rec3
      table fee).mono fun t done => refused .refl (fetch_reserved few kind) done
  · exact (refuse_many (refuses (s := ⟨_, r3, f3, countStore (j.under 80) v m2, fs3⟩) ready user
      h.area frame extra
      (le_trans h.enough spent.grown.room) (by rw [← link] at ret; exact ret) (at3 _))
      (by omega)).mono fun t done => refused spent (fetch_many few many) done
  · exact (refuse_long (refuses (s := ⟨_, r3, f3, m3, fs3⟩) ready user h.area
      h.frame h.extra h.enough ret (at3 _))
      (by omega)).mono fun t done => refused .refl (fetch_long long) done
  rw [Bool.not_eq_true] at off
  have code3 := (ready.1 _ _ extra).1
  have ret3 := ret
  rw [← link] at ret3
  have byte3 : readLE (countStore (j.under 80) v m2) (record btcdAMD64OpcodesBase v.op) 1 =
      wide v.op := by
    rw [Btcd.RiscV.readByte, code3.dispatch.table.value v.op]
    rfl
  have home : v.a.sp - word 72 + word 72 = v.a.sp := BitVec.sub_add_cancel _ _
  have over : v.a.sp - word 72 + word 80 = v.a.sp + 8 := by
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have read : UserSpan j.p.readable (v.a.sp - word 72) 80 :=
    user.read (held.low (k := 72) (n := 80) held.read (by omega) (by omega))
  refine .block (execute_branch (j := j.under 80) other (h.stored least).2.2 user code3.code.2.2
    code3.code.1 (user.read first) byte3 ((same3 0 (by decide)).trans vm) rec3)
    fun ⟨_, r4, f4, m4, fs4⟩ ⟨mem4, regs4, pc4⟩ => ?_
  dsimp only at mem4 regs4 pc4
  subst mem4
  have same4 (k : Nat) (far : k ≠ 2 ∧ k ≠ 8 ∧ k ≠ 9 ∧ k ≠ 10) : r4 k = r k :=
    (regs4 k far.1 far.2.1 far.2.2.1 far.2.2.2).trans (same3 k ⟨far.1, far.2.1, far.2.2.1⟩)
  have at4 (off : Nat) : Runs (btcdAMD64ExecuteOpcodeBase + word off) (v.a.sp - word 72) v.g
      ⟨btcdAMD64ExecuteOpcodeBase + word off, r4, f4, countStore (j.under 80) v m2, fs4⟩ :=
    ⟨rfl, (same4 4 (by decide)).trans sp, (same4 14 (by decide)).trans thread,
      (same4 46 (by decide)).trans low, (same4 47 (by decide)).trans high⟩
  by_cases reached : v.st.conditions.all id = true ∨ (Opcode.ofByte v.op).isConditional = true
  · rw [ite_eq_left (show (countState _ _ _).conditions.all id = true ∨ _ from reached)] at pc4
    subst pc4
    have given := h.poised least short off reached
    refine .block (execute_calls code3.code.2.2 code3.code.1 ?_ (at4 _))
      fun t ⟨enters, regs5⟩ => ?_
    · rw [show v.a.sp - word 72 - 8 = v.a.sp - word 80 from BitVec.sub_sub _ _ _]
      exact user.write (held.low (k := 80) (n := 8) held.write (by omega) (by omega))
    have same5 (k : Nat) (far : (k ≠ 2 ∧ k ≠ 8 ∧ k ≠ 9 ∧ k ≠ 10) ∧ k ≠ 4) : t.regs k = r k :=
      (regs5 k far.2).trans (same4 k far.1)
    refine (go given (fetch_run least short off reached) t enters ⟨(same5 0 (by decide)).trans vm,
      (same5 3 (by decide)).trans rec, (same5 1 (by decide)).trans ptr,
      (same5 7 (by decide)).trans len, (same5 6 (by decide)).trans cap⟩).bind
      fun u ⟨run6, last, done, I, extra6⟩ => ?_
    have code6 := (ready.1 _ _ extra6).1.code
    refine Served.block (execute_leaves code6.2.2 code6.1 read run6 (by
      rw [home, last]
      exact ret)) fun w ⟨run7, rax, mem7⟩ => .done ⟨?_, ?_⟩
    · rwa [home, over, last] at run7
    · rw [rax, mem7]
      exact done
  · rw [ite_eq_right (show ¬((countState _ _ _).conditions.all id = true ∨ _) from reached)] at pc4
    subst pc4
    obtain ⟨idle, other⟩ := not_or.mp reached
    refine .block (execute_stops code3.code.2.2 code3.code.1 read (at4 _) (by
      rw [home]
      exact ret3)) fun w ⟨run5, rax, mem5⟩ => .done ⟨?_, ?_⟩
    · rw [home, over] at run5
      dsimp only at run5
      rwa [link] at run5
    · rw [rax, mem5]
      have skip : v.st.conditions.all id = false := by simpa using idle
      exact early _ _ ⟨h.skipped least short off skip (by simpa using other), .inr skip⟩

/-- executeOpcode with any contract of the dispatcher. The first stores of the method go to its
frame, so the result `post` has to survive them. -/
theorem execute_with {post : Memory → Word → Memory → Prop} (ready : ExecuteReady j lib d)
    (e : AtDecoded (j.under 80) v s)
    (wrap : ∀ mid err heap, GoSpent j.H v.a.sp
      (slots v.a.sp :: cells j.pl v.conds v.room j.ctx.sigVersion) 0 s.mem mid →
        post mid err heap → post s.mem err heap)
    (early : ∀ mid err heap, Early (j.under 80) v mid err heap → post mid err heap)
    (go : ∀ mid, Decoded (j.under 80) v mid → (∀ x, v.a.Off x → mid x = s.mem x) →
      Calls j lib v mid (post mid)) :
    Served j.p lib (fun t => Back s t ∧ post s.mem (t.regs 0) t.mem) s := by
  obtain ⟨_, r, f, m, fs⟩ := s
  obtain ⟨⟨rfl, stack, thread, low, high⟩, ret, user, args, h⟩ := e
  dsimp only at stack thread low high ret args h wrap go ⊢
  have deep : j.need + 80 ≤ v.a.depth := h.area.1
  have top : v.a.top = 48 := h.area.2
  have fr := h.frame
  have held := fr.held
  have up : v.a.sp = v.a.sp - word 72 + 72 := (BitVec.sub_add_cancel _ _).symm
  have code := (ready.1 _ _ h.extra).1.code
  have writes := execute_writes (m := m) (r := r) v.a.sp
  have same1 := area_writes held (by omega) (by omega) writes
  have h1 := h.touch same1
  have spent := h.framed (rs := cells j.pl v.conds v.room j.ctx.sigVersion)
    (show 72 ≤ v.a.depth by omega) writes
  have link := link_spent fr top h.holds.owned spent
  refine .block (execute_opens (sp := v.a.sp - word 72) code.2.2 code.1
    (user.write (held.low held.write (by omega) (by omega))) (stack.trans up)
    (by rw [thread]; exact user.read fr.guard.2.1)
    (by rw [thread, ← up]; have := fr.bound; omega))
    fun ⟨_, r1, f1, m1, fs1⟩ ⟨pc1, sp1, regs1, mem1⟩ => ?_
  dsimp only at pc1 sp1 regs1 mem1
  subst pc1 mem1
  have same (k : Nat) (far : k ≠ 4 ∧ k ≠ 5) : r1 k = r k := regs1 k far.1 far.2
  obtain ⟨vm, rec, ptr, len, cap⟩ := args
  refine (execute_rest (s := ⟨_, r1, f1, _, fs1⟩) ready user h1 (early _) (go _ h1 same1)
    ⟨rfl, sp1, (same 14 (by decide)).trans thread, (same 46 (by decide)).trans low,
      (same 47 (by decide)).trans high⟩
    ⟨(same 0 (by decide)).trans vm, (same 3 (by decide)).trans rec, (same 1 (by decide)).trans ptr,
      (same 7 (by decide)).trans len, (same 6 (by decide)).trans cap⟩
    (by rw [← link] at ret; exact ret)).mono fun t ⟨back, done⟩ => ⟨?_, wrap _ _ _ spent done⟩
  unfold Back
  dsimp only at back ⊢
  rwa [stack, thread, ← link]

/-- executeOpcode does what the Script rule says for every opcode, if the
dispatcher does so. -/
theorem execute_runs (ready : ExecuteReady j lib d)
    (run : ∀ op, Handles j lib btcdAMD64DispatchOpcodeBase dispatchArgs op)
    (e : AtExecute (j.under 80) v s) :
    Served j.p lib (fun t => Back s t ∧
      After (j.under 80) v s.mem (fetchRule j.ctx v) (t.regs 0) t.mem) s := by
  refine execute_with
    (post := fun m err heap => After (j.under 80) v m (fetchRule j.ctx v) err heap) ready
    e.toAtDecoded (fun _ _ _ spent done => After.prepend spent done)
    (fun _ _ _ early => early.1) fun mid h _ poised rule t enters pass => ?_
  have given : Given (j.under 80) (v.counted j.ctx) (countStore (j.under 80) v mid) :=
    ⟨poised, e.small⟩
  obtain ⟨spent, _, _⟩ := h.marked
  refine (dispatched run given e.user enters pass).mono fun u ⟨run, done⟩ => ⟨run,
    (After.link given done).trans (link_spent h.frame h.area.2 h.holds.owned spent), ?_, v.I,
    j.steady _ _ _ u.mem given.extra fun x mem => ⟨mem,
      (given.holds.inputs (J := v.I) given.frame given.area.2.ge done.spent x mem).2⟩⟩
  rw [rule]
  exact After.prepend spent done

end BtcLean.Impl.ISA.X86.Loop
