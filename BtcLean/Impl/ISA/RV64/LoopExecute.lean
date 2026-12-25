import BtcLean.Impl.ISA.LoopChecks
import BtcLean.Impl.ISA.RV64.LoopEvery
import BtcLean.Impl.ISA.RV64.LoopExecuteCode
import BtcLean.Impl.ISA.RV64.OpIfStore

/-!
  # btcd's executeOpcode on RV64

  executeOpcode checks an opcode and passes it to the dispatcher. The proof joins
  the blocks of the function with the theorem about the dispatcher.

  Checked claims:
  * executeOpcode does what the Script rule says for every opcode, every state
    of the loop and every branch. This includes disabled opcodes, long pushes and
    the limit of 201 opcodes.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Handler (Avoids Body Ground Stage ground home)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Segwit (puts puts_changes puts_new)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (InData Names Permitted record rvData word)
open BtcLean.Script (Opcode ScriptError)

set_option maxRecDepth 100000

/-- The state at the first instruction of executeOpcode. -/
structure Fetches (j : Job) (v : Visit) (s : State) : Prop where
  /-- Execution is at the entry. -/
  pc : s.pc = btcdRV64ExecuteOpcodeBase
  /-- The return link is even. -/
  even : s.regs 1 &&& ~~~1 = s.regs 1
  /-- The stack pointer. -/
  stack : s.regs 2 = v.a.sp
  /-- The goroutine. -/
  thread : s.regs 27 = v.g
  /-- The arguments. -/
  args : dispatchArgs j.pl.vm (record btcdRV64OpcodesBase v.op) v.data s.regs
  /-- The memory. -/
  fetched : Fetched j v s.mem

/-- executeOpcode does what the Script rule says for every opcode. -/
def Executes (j : Job) (lib : Library) : Prop :=
  ∀ (v : Visit) (s : State), Fetches j v s → Served j.p lib (fun t => Back s t ∧
    After j v s.mem (fetchRule j.ctx v) (t.regs 10) t.mem) s

variable {j : Job} {lib : Library} {v : Visit} {m m0 m1 : Memory} {r : Nat → Word} {op : UInt8}
  {off next cost : Nat} {link data text len : Word} {e : ScriptError}

namespace Checks

/-- The memory after the first stores of executeOpcode. -/
def opening (m : Memory) (sp link data : Word) : Memory :=
  puts m sp [(0, 8, link), (0, 8, link), (96, 8, data)]

/-- They change the frame and the argument slots. -/
theorem opening_writes (sp link data : Word) :
    Changes [(sp - word 72, 72), slots sp] m (opening m (sp - word 72) link data) := by
  have h := puts_changes (m := m) (sp := sp - word 72) (parts := [(0, 72), (80, 40)])
    (l := [(0, 8, link), (0, 8, link), (96, 8, data)]) rfl
  simp only [List.map_cons, List.map_nil] at h
  rwa [show sp - word 72 + word 0 = sp - word 72 from BitVec.add_zero _,
    show sp - word 72 + word 80 = sp + word 8 by
      rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl] at h

/-- A register that the walks do not use. -/
theorem lookup_scratch {known : Known} (still : scratch known = true) {k : Nat}
    (far : k < 5 ∨ 9 < k) : known.lookup k = none := by
  rw [List.lookup_eq_none_iff]
  intro e mem
  have := List.all_eq_true.mp still e mem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  simp only [bne_iff_ne]
  omega

/-- The register for the opcode at the start of a walk. -/
theorem agree_five (five : r 5 = wide op) : Agree [(5, wide op)] r r := by
  refine ⟨fun k w look => ?_, fun k _ => rfl⟩
  simp only [List.lookup_cons, List.lookup_nil] at look
  split at look
  · rename_i eq
    rw [beq_iff_eq.mp eq, five]
    exact Option.some.inj look
  · cases look

/-- executeOpcode reaches the block for the first test of its opcode. -/
theorem enters (h : Fetched j v m)
    (code : Linked j.p v.I m (btcdRV64ExecuteOpcodeBase, btcdRV64ExecuteOpcode))
    (table : OpTable j.p v.I btcdRV64OpcodesBase m) (deep : 72 ≤ v.a.depth)
    (sp : r 2 = v.a.sp) (thread : r 27 = v.g) (rec : r 11 = record btcdRV64OpcodesBase v.op) :
    CheckedArrives j.p ⟨btcdRV64ExecuteOpcodeBase, r, m⟩ fun t =>
      t.pc = btcdRV64ExecuteOpcodeBase + word (first v.op) ∧ t.regs 2 = v.a.sp - word 72 ∧
        t.regs 27 = r 27 ∧ (∀ k, 9 < k → k < 15 → t.regs k = r k) ∧ t.regs 5 = wide v.op ∧
        t.mem = opening m (v.a.sp - word 72) (r 1) (r 12) := by
  have f := h.frame
  have top := h.area.2
  have frame := f.callee (k := 72) (d := 0) (top := 120) (by omega) (by omega) rfl
  have up : v.a.sp = v.a.sp - word 72 + 72 := (BitVec.sub_add_cancel _ _).symm
  have floor := f.held.deep
  have same := area_writes f.held deep top.ge (opening_writes v.a.sp (r 1) (r 12) (m := m))
  obtain ⟨⟨_, r1, _⟩, path1, rfl, sp1, g1, keep1, rfl⟩ := opened (sp := v.a.sp - word 72)
    code.2.2 code.1 (sp.trans up) (by rw [thread]; exact ⟨f.guard.1, f.guard.2.1⟩)
    (by rw [thread, ← up]; have := f.bound; omega)
    (f.held.low f.held.write deep (by omega)) frame.aligned
  dsimp only at sp1 g1 keep1
  have image := (area_frame f same).mapped code.2.1 (fun i hi =>
    (same _ (f.off _ (code.2.1.2 i hi))).trans (code.2.2 i hi))
  have rec1 := (keep1 11 (by decide) (by decide)).trans rec
  have entry := (table.fixed v.op).2 0 (by decide)
  have open_ := (table.read v.op).2 0 (by decide)
  rw [show record btcdRV64OpcodesBase v.op + BitVec.ofNat 64 0 = record btcdRV64OpcodesBase v.op
    from BitVec.add_zero _] at entry open_
  obtain ⟨⟨_, r2, _⟩, path2, rfl, rfl, rfl⟩ := reads (op := v.op) (r := r1) image code.1
    (by rw [rec1]; exact open_) (by
      rw [rec1]
      simp [readLE, same _ (f.off _ entry), table.value v.op, wide])
  obtain ⟨at_, still, five, _⟩ := walks_every v.op
  obtain ⟨⟨_, r3, m3⟩, path3, pc3, mem3, agree⟩ := walk_run (off := 52) code_valid image code.1 60
    (by decide) (agree_five (op := v.op) (r := put r1 5 (wide v.op)) rfl)
  rw [at_] at pc3
  have keep (k : Nat) (far : k < 5 ∨ 9 < k) : r3 k = r1 k := by
    refine (agree.2 k (lookup_scratch still far)).trans ?_
    simp [put_apply, show k ≠ 5 by omega]
  exact ⟨_, path1.trans (path2.trans path3), pc3, (keep 2 (by decide)).trans sp1,
    (keep 27 (by decide)).trans g1, fun k low high => (keep k (.inr low)).trans (keep1 k low high),
    agree.1 5 _ five, mem3⟩

/-- A block with its message returns an error. -/
theorem fails (code : ErrorCode (ground j v m0) lib)
    (own : Linked j.p v.I m0 (btcdRV64ExecuteOpcodeBase, btcdRV64ExecuteOpcode))
    (b : Body (ground j v m0) (v.a.sp - word 72) j.need 72 40 (home (ground j v m0)) m0 cost
      [(0, link)] m)
    (fills : Fills off next) (ends : Ends next)
    (even : btcdRV64ExecuteOpcodeBase + word next &&& ~~~1 =
      btcdRV64ExecuteOpcodeBase + word next)
    (sp : r 2 = v.a.sp - word 72) (g : r 27 = v.g)
    (enough : j.fee ≤ j.H.room m0) (fee : cost + j.H.charge 24 ≤ j.fee) :
    Served j.p lib (fun t => t.pc = link &&& ~~~1 ∧ t.regs 2 = v.a.sp ∧ t.regs 27 = v.g ∧
        After j v m0 (.error e) (t.regs 10) t.mem)
      ⟨btcdRV64ExecuteOpcodeBase + word off, r, m⟩ := by
  refine .block (fills _ _ _ _ (own.now b.stage.frame) own.1 sp b.low.2.1 b.low.2.2)
    fun ⟨_, r1, m1⟩ ⟨pc1, link1, sp1, g1, type1, value1, x, y, z, mem1⟩ => ?_
  dsimp only at pc1 link1 sp1 g1 type1 value1 mem1
  subst pc1
  let error : Segwit.Fields := [(48, 8, x), (56, 8, y), (64, 8, z)]
  have b1 := b.puts (st := error) (q := [(0, link)]) (by decide) rfl rfl
  rw [show puts m (v.a.sp - word 72) error = m1 from mem1.symm] at b1
  refine b1.box code.box link1 even sp1 type1 value1 rfl (by decide) rfl (by decide) (by decide)
    (fee.trans enough) fun ⟨_, r2, m2⟩ pc2 sp2 g2 b2 _ => ?_
  dsimp only at pc2 sp2 g2 b2
  subst pc2
  have keep : readLE m2 (v.a.sp - word 72) 8 = link := by
    have := b2.words _ (.head _)
    rwa [show v.a.sp - word 72 + word 0 = v.a.sp - word 72 from BitVec.add_zero _] at this
  refine .block (ends _ _ _ _ link (own.now b2.stage.frame) own.1 sp2
    (slot_first 8 b2.low.1 b2.low.2.2 (by decide) (by decide)) keep)
    fun t ⟨pc3, sp3, g3, bad, mem3⟩ => .done ⟨pc3, ?_, g3.trans (g2.trans (g1.trans g)), ?_⟩
  · rw [sp3]
    exact BitVec.sub_add_cancel _ _
  · rw [bad, mem3]
    exact b2.failed fee (by decide)

/-- A block that puts the name of the opcode into its message returns an
error. -/
theorem names (code : ErrorCode (ground j v m0) lib)
    (own : Linked j.p v.I m0 (btcdRV64ExecuteOpcodeBase, btcdRV64ExecuteOpcode))
    (table : OpTable j.p v.I btcdRV64OpcodesBase m0)
    (stage : Stage (ground j v m0) v.a m0) (deep : 72 + j.need ≤ v.a.depth) (top : v.a.top = 48)
    (keep : readLE m0 (v.a.sp - word 72) 8 = link)
    (asks : AsksTwo off next text len) {last : Nat} (fills : Fills next last) (ends : Ends last)
    (even : btcdRV64ExecuteOpcodeBase + word next &&& ~~~1 =
      btcdRV64ExecuteOpcodeBase + word next)
    (even' : btcdRV64ExecuteOpcodeBase + word last &&& ~~~1 =
      btcdRV64ExecuteOpcodeBase + word last)
    (constant : InData rvData text len) (short : len.toNat ≤ 50)
    (sp : r 2 = v.a.sp - word 72) (g : r 27 = v.g)
    (self : r 11 = record btcdRV64OpcodesBase v.op) (enough : j.fee ≤ j.H.room m0)
    (fee : ∀ n ≤ 128, j.H.charge n + j.H.charge 24 ≤ j.fee) :
    Served j.p lib (fun t => t.pc = link &&& ~~~1 ∧ t.regs 2 = v.a.sp ∧ t.regs 27 = v.g ∧
        After j v m0 (.error e) (t.regs 10) t.mem)
      ⟨btcdRV64ExecuteOpcodeBase + word off, r, m0⟩ := by
  have b := stage.body (args := 40) deep rfl top (fun _ h => h)
  rw [keep] at b
  have slot (o : Word) (fits : o.toNat + 8 ≤ 32) (even : o.toNat % 8 = 0) :
      DataAccess j.p.readable (record btcdRV64OpcodesBase v.op + o) 8 :=
    Spend.rvSlot (table.read v.op) (record_lined table.lined) fits (by decide) even
  obtain ⟨name, _, size⟩ := code.names v.op
  refine .block (asks _ _ _ _ own.2.2 own.1 self (slot 8 (by decide) (by decide))
    (slot 16 (by decide) (by decide)))
    fun ⟨_, r1, m1⟩ ⟨pc1, link1, sp1, g1, buf1, a1, n1, a2, n2, mem1⟩ => ?_
  dsimp only at pc1 link1 sp1 g1 buf1 a1 n1 a2 n2 mem1
  subst pc1 mem1
  have pay := fee ((r1 12).toNat + (r1 14).toNat) (by
    rw [n1, n2]
    change (readLE m1 (record btcdRV64OpcodesBase v.op + 16) 8).toNat ≤ 22 at size
    omega)
  refine b.two code link1 even (sp1.trans sp) buf1 (by rw [a1, n1]; exact constant)
    (by rw [a2, n2]; exact name) rfl (by decide) (by decide)
    (by change 0 + j.H.charge _ ≤ j.H.room m1; omega)
    fun ⟨_, r2, m2⟩ pc2 sp2 g2 b2 => ?_
  dsimp only at pc2 sp2 g2 b2
  subst pc2
  exact fails code own b2 fills ends even' sp2 (g2.trans (g1.trans g)) enough
    (by rw [Nat.zero_add]; exact pay)

/-- The call of the dispatcher and the return after it. -/
theorem passes (O : Obligations j lib)
    (own : ∀ I m, j.extra I m → Linked j.p I m (btcdRV64ExecuteOpcodeBase, btcdRV64ExecuteOpcode))
    (given : Given ((j.under 104).under 72) v m) (sp : r 2 = v.a.sp - word 72) (g : r 27 = v.g)
    (args : dispatchArgs j.pl.vm (record btcdRV64OpcodesBase v.op) v.data r)
    (keep : readLE m (v.a.sp - word 72) 8 = link) :
    Served j.p lib (fun t => t.pc = link &&& ~~~1 ∧ t.regs 2 = v.a.sp ∧ t.regs 27 = v.g ∧
        After ((j.under 104).under 72) v m (opcodeRule j.ctx v.op v.data.bytes v.next v.st)
          (t.regs 10) t.mem)
      ⟨btcdRV64ExecuteOpcodeBase + word 600, r, m⟩ := by
  have code := own _ _ given.extra
  have lower : Given (j.under 104) (v.lower 72) m := given.lower (fun _ _ => rfl) rfl
  have engine : Engine j.p v.I j.ctx j.pl m := given.holds.engine
  refine .block (calls (vm := j.pl.vm) code.2.2 code.1 args.1 engine.read engine.lax.1)
    fun ⟨_, r1, m1⟩ ⟨pc1, link1, ⟨sp1, g1, keep1⟩, mem1⟩ => ?_
  dsimp only at pc1 link1 sp1 g1 keep1 mem1
  subst pc1 mem1
  have next : btcdRV64ExecuteOpcodeBase + word 690 &&& ~~~1 =
    btcdRV64ExecuteOpcodeBase + word 690 := by decide
  obtain ⟨a10, a11, a12, a13, a14⟩ := args
  refine (dispatch_every O v.op (v.lower 72) ⟨_, r1, m1⟩ rfl {
    pc := rfl
    even := by dsimp only; rw [link1, next]
    stack := sp1.trans sp
    thread := g1.trans g
    args := ⟨(keep1 10 (by decide) (by decide)).trans a10,
      (keep1 11 (by decide) (by decide)).trans a11, (keep1 12 (by decide) (by decide)).trans a12,
      (keep1 13 (by decide) (by decide)).trans a13, (keep1 14 (by decide) (by decide)).trans a14⟩
    given := lower }).bind fun ⟨_, r2, m2⟩ ⟨⟨pc2, sp2, g2⟩, done⟩ => ?_
  dsimp only at pc2 sp2 g2 done
  have link2 : readLE m2 (v.a.sp - word 72) 8 = link := (After.link lower done).trans keep
  have all := After.raise given (by decide) .refl done
  rw [link1] at pc2
  subst pc2
  have extra2 := j.steady _ _ _ m2 lower.extra fun x mem =>
    ⟨mem, (lower.holds.inputs (J := v.I) lower.frame lower.area.2.ge done.1 x mem).2⟩
  have code2 := own _ _ extra2
  have base : r2 2 = v.a.sp - word 72 := sp2.trans (sp1.trans sp)
  have slot : DataAccess j.p.readable (v.a.sp - word 72) 8 := by
    have := lower.frame.load (off := 0) (by rw [lower.area.2]; decide) rfl
    rwa [show (v.lower 72).a.sp + word 0 = v.a.sp - word 72 from BitVec.add_zero _] at this
  refine Served.block (closes_run _ _ _ _ link code2.2.2 code2.1 base slot link2)
    fun ⟨_, r3, m3⟩ ⟨pc3, sp3, g3, res, mem3⟩ => .done ⟨pc3, ?_, ?_, ?_⟩
  · exact sp3.trans (BitVec.sub_add_cancel _ _)
  · exact g3.trans (g2.trans (g1.trans g))
  · dsimp only at res mem3 ⊢
    rw [res, mem3]
    exact all

/-- The flags have no bit for the policy rule on constant script codes. -/
theorem flags_constant (flags : Script.Flags) : Spend.flagWord flags &&& 1048576 = 0 := by
  cases flags
  decide +revert +kernel

/-- The checks keep the arguments. -/
theorem Same.args {t : Nat → Word} {vm rec : Word} {x : Multisig.Item} (h : Same r t)
    (args : dispatchArgs vm rec x r) : dispatchArgs vm rec x t := by
  obtain ⟨a10, a11, a12, a13, a14⟩ := args
  have keep := h.2.2
  exact ⟨(keep 10 (by decide) (by decide)).trans a10, (keep 11 (by decide) (by decide)).trans a11,
    (keep 12 (by decide) (by decide)).trans a12, (keep 13 (by decide) (by decide)).trans a13,
    (keep 14 (by decide) (by decide)).trans a14⟩

/-- The store of the count keeps the link in the frame. -/
theorem counted_link (h : Holds j.p j.H v.a v.I j.ctx j.pl v.conds v.room v.st m)
    (f : GoFrame j.p j.H v.a v.g v.I m m) (deep : 72 ≤ v.a.depth) (top : v.a.top = 48) :
    readLE (countStore j v m) (v.a.sp - word 72) 8 = readLE m (v.a.sp - word 72) 8 := by
  by_cases yes : Counts j.ctx v.op
  · rw [countStore_new yes]
    have cell : GoOwned j.p j.H v.a v.I (j.pl.vm + 376) 8 m :=
      h.owned (j.pl.vm + 376, 8) (by simp [cells, openWords])
    have away := (cell.callee (k := 72) (d := 0) (top := 120) f (by omega) (by omega)).frame
      (f.callee (k := 72) (d := 0) (top := 120) (by omega) (by omega) rfl) (off := 0) (l := 8)
      (by change 0 + 8 ≤ 120; decide)
    rw [show (v.a.callee 72 0 120).sp + word 0 = v.a.sp - word 72 from BitVec.add_zero _] at away
    exact away.flip.read_store _ _
  · rw [countStore_same yes]

/-- What executeOpcode has to reach from the memory `m`. -/
def Finish (j : Job) (v : Visit) (m : Memory) (link : Word) (t : State) : Prop :=
  t.pc = link &&& ~~~1 ∧ t.regs 2 = v.a.sp ∧ t.regs 27 = v.g ∧
    After j v m (fetchRule j.ctx v) (t.regs 10) t.mem

/-- The last test: a branch that does not run passes only the conditional
opcodes. The opcode is counted already. -/
theorem tests (O : Obligations j lib)
    (own : ∀ I m, j.extra I m → Linked j.p I m (btcdRV64ExecuteOpcodeBase, btcdRV64ExecuteOpcode))
    (h : Fetched ((j.under 104).under 72) v m)
    (few : countWith j.ctx v.op v.st.opCount ≤ 201) (short : v.data.bytes.length ≤ 520)
    (on : (Opcode.ofByte v.op).isDisabled = false) (free : ¬(v.op = 101 ∨ v.op = 102))
    (sp : r 2 = v.a.sp - word 72) (g : r 27 = v.g)
    (args : dispatchArgs j.pl.vm (record btcdRV64OpcodesBase v.op) v.data r)
    (keep : readLE m (v.a.sp - word 72) 8 = link) :
    Served j.p lib (Finish ((j.under 104).under 72) v m link)
      ⟨btcdRV64ExecuteOpcodeBase + word 430, r, countStore j v m⟩ := by
  obtain ⟨spent, calm, holds⟩ := h.stored few
  change GoSpent j.H v.a.sp _ 0 m (countStore j v m) at spent
  change Calm j.p j.H v.a v.I v.I j.pl.vm m (countStore j v m) at calm
  change Holds j.p j.H v.a v.I j.ctx j.pl v.conds v.room (countState j.ctx v.op v.st)
    (countStore j v m) at holds
  have deep : j.need + 104 + 72 ≤ v.a.depth := h.area.1
  have top : v.a.top = 48 := h.area.2
  have extra : j.extra v.I (countStore j v m) := j.steady _ _ _ _ h.extra calm.1
  have code := own _ _ extra
  have table := (O.known _ _ extra).table
  have engine := holds.engine
  have keep2 := (counted_link h.holds h.frame (by omega) top).trans keep
  have back {t : State} {out : Except ScriptError Script.ExecState}
      (rule : fetchRule j.ctx v = out)
      (done : t.pc = link &&& ~~~1 ∧ t.regs 2 = v.a.sp ∧ t.regs 27 = v.g ∧
        After ((j.under 104).under 72) (v.counted j.ctx) (countStore j v m) out (t.regs 10)
          t.mem) : Finish ((j.under 104).under 72) v m link t := by
    refine ⟨done.1, done.2.1, done.2.2.1, ?_⟩
    change After _ v m (fetchRule j.ctx v) _ _
    rw [rule]
    exact After.prepend spent done.2.2.2
  have pass (reached : v.st.conditions.all id = true ∨
      (Opcode.ofByte v.op).isConditional = true) (r3 : Nat → Word) (sp3 : r3 2 = v.a.sp - word 72)
      (g3 : r3 27 = v.g)
      (args3 : dispatchArgs j.pl.vm (record btcdRV64OpcodesBase v.op) v.data r3) :
      Served j.p lib (Finish ((j.under 104).under 72) v m link)
        ⟨btcdRV64ExecuteOpcodeBase + word 600, r3, countStore j v m⟩ :=
    (passes O own (v := v.counted j.ctx) (h.given few short on reached) sp3 g3 args3 keep2).mono
      fun t done => back (fetch_run few short on reached) done
  have open_ := (table.read v.op).2 0 (by decide)
  rw [show record btcdRV64OpcodesBase v.op + BitVec.ofNat 64 0 = record btcdRV64OpcodesBase v.op
    from BitVec.add_zero _] at open_
  refine .block (separates (vm := j.pl.vm) (op := v.op) code.2.2 code.1 args.1 engine.read
    engine.lined.1 (by rw [engine.flags]; exact flags_constant _) (by rw [args.2.1]; exact open_)
    (by rw [args.2.1]; simp [readLE, table.value v.op, wide]))
    fun ⟨_, r1, m1⟩ ⟨pc1, same1, five1, mem1⟩ => ?_
  dsimp only at pc1 same1 five1 mem1
  subst pc1 mem1
  have args1 := same1.args args
  have sp1 := same1.1.trans sp
  have g1 := same1.2.1.trans g
  by_cases live : v.st.conditions.all id = true
  · refine .block (runs (vm := j.pl.vm) (conds := v.conds) (outer := v.st.conditions.tail)
      code.2.2 code.1 args1.1 engine.read engine.lined.1 ?_)
      fun ⟨_, r2, m2⟩ ⟨pc2, same2, mem2⟩ => ?_
    · rcases shape : v.st.conditions with _ | ⟨c, outer⟩
      · have := holds.record.2.1
        change _ = word v.st.conditions.length at this
        rw [shape] at this
        exact .inl this
      obtain ⟨at_, len, few', small, value⟩ := holds.last (c := c) (outer := outer) shape
      have cell : GoOwned j.p j.H v.a v.I v.conds (8 * v.room) (countStore j v m) :=
        holds.owned (v.conds, 8 * v.room) (by simp [cells])
      exact .inr ⟨by change outer.length + 1 < _; omega, len, at_,
        OpIf.last_access cell.read holds.conditions.1 few',
        value.trans (condWord_runs.mpr (by rw [← shape]; exact live))⟩
    · dsimp only at pc2 same2 mem2
      subst pc2 mem2
      exact pass (.inl live) r2 (same2.1.trans sp1) (same2.2.1.trans g1) (same2.args args1)
  · rcases shape : v.st.conditions with _ | ⟨c, outer⟩
    · rw [shape] at live
      exact absurd rfl live
    obtain ⟨at_, len, few', small, value⟩ := holds.last (c := c) (outer := outer) shape
    have cell : GoOwned j.p j.H v.a v.I v.conds (8 * v.room) (countStore j v m) :=
      holds.owned (v.conds, 8 * v.room) (by simp [cells])
    refine .block (idles (vm := j.pl.vm) (conds := v.conds) (outer := outer) code.2.2 code.1
      args1.1 engine.read engine.lined.1 (by omega) len at_
      (OpIf.last_access cell.read holds.conditions.1 few') (by
        rw [value]
        exact fun one => live (by rw [shape]; exact condWord_runs.mp one)))
      fun ⟨_, r2, m2⟩ ⟨pc2, same2, five2, mem2⟩ => ?_
    dsimp only at pc2 same2 five2 mem2
    subst pc2 mem2
    obtain ⟨_, _, _, at_, still, nil⟩ := walks_every v.op
    refine .block (walk_run (off := 560) code_valid code.2.2 code.1 60 (by decide)
      (agree_five (op := v.op) (five2.trans five1))) fun ⟨_, r3, m3⟩ ⟨pc3, mem3, agree⟩ => ?_
    dsimp only at pc3 mem3 agree
    rw [at_] at pc3
    subst pc3 mem3
    by_cases kind : (Opcode.ofByte v.op).isConditional = true
    · have goes : last v.op = 600 := ite_eq_left ⟨kind, not_or.mp free⟩
      have keep3 (k : Nat) (far : k < 5 ∨ 9 < k) : r3 k = r2 k :=
        agree.2 k (lookup_scratch (still goes) far)
      have same3 : Same r2 r3 := ⟨keep3 2 (by decide), keep3 27 (by decide),
        fun k low _ => keep3 k (.inr low)⟩
      rw [goes]
      exact pass (.inr kind) r3 (same3.1.trans (same2.1.trans sp1))
        (same3.2.1.trans (same2.2.1.trans g1)) (same3.args (same2.args args1))
    · have goes : last v.op = 704 := ite_eq_right fun both => kind both.1
      obtain ⟨ten, two, thread⟩ := nil goes
      have sp3 : r3 2 = v.a.sp - word 72 := (agree.2 2 two).trans (same2.1.trans sp1)
      have frame2 := (spent.frame h.frame (h.holds.spare h.frame top.ge)).rebase
      have slot : DataAccess j.p.readable (v.a.sp - word 72) 8 := by
        have := (frame2.callee (k := 72) (d := 0) (top := 120) (by omega) (by omega) rfl).load
          (off := 0) (by change 0 + 8 ≤ 120; decide) rfl
        rwa [show (v.a.callee 72 0 120).sp + word 0 = v.a.sp - word 72 from
          BitVec.add_zero _] at this
      rw [goes]
      refine .block (closes_skip _ _ _ _ link code.2.2 code.1 sp3 slot keep2)
        fun t ⟨pc4, sp4, g4, res, mem4⟩ => .done ⟨pc4, ?_, ?_, ?_⟩
      · exact sp4.trans (BitVec.sub_add_cancel _ _)
      · exact g4.trans ((agree.2 27 thread).trans (same2.2.1.trans g1))
      · rw [res, mem4, agree.1 10 0 ten]
        exact h.skipped few short on (by simpa using live) (by simpa using kind)

/-- One opcode too many. -/
theorem exceeds (O : Obligations j lib)
    (own : ∀ I m, j.extra I m → Linked j.p I m (btcdRV64ExecuteOpcodeBase, btcdRV64ExecuteOpcode))
    (h : Fetched ((j.under 104).under 72) v m)
    (many : countWith j.ctx v.op v.st.opCount = 202)
    (sp : r 2 = v.a.sp - word 72) (g : r 27 = v.g)
    (keep : readLE (countStore j v m) (v.a.sp - word 72) 8 = link) :
    Served j.p lib (Finish ((j.under 104).under 72) v m link)
      ⟨btcdRV64ExecuteOpcodeBase + word 368, r, countStore j v m⟩ := by
  obtain ⟨spent, same, frame, stage⟩ := h.stage
  change GoSpent j.H v.a.sp _ 0 m (countStore j v m) at spent
  change ∀ x, v.I x → countStore j v m x = m x at same
  change Stage (ground j v (countStore j v m)) v.a (countStore j v m) at stage
  have deep : j.need + 104 + 72 ≤ v.a.depth := h.area.1
  have extra : j.extra v.I (countStore j v m) :=
    j.steady _ _ _ _ h.extra fun x mem => ⟨mem, same x mem⟩
  obtain ⟨e, rule⟩ := fetch_many (ctx := j.ctx) (v := v) h.holds.count.2 (by omega)
  have b := stage.body (size := 72) (d := j.need) (args := 40) (by omega) rfl h.area.2
    fun _ mem => mem
  rw [keep] at b
  have enough : j.fee ≤ j.H.room (countStore j v m) := le_trans h.enough spent.grown.room
  refine (fails (e := e) (O.error v _ extra) (own _ _ extra) b many_fills many_ends (by decide)
    sp g enough (by have := O.message 0 (by decide); omega)).mono fun t done =>
      ⟨done.1, done.2.1, done.2.2.1, ?_⟩
  change After _ v m (fetchRule j.ctx v) _ _
  rw [rule]
  exact After.prepend spent done.2.2.2

end Checks

open Checks in
/-- executeOpcode does what the Script rule says for every opcode and every state
of the loop, if the dispatcher has its function proofs. -/
theorem execute_every (O : Obligations j lib)
    (own : ∀ I m, j.extra I m →
      Linked j.p I m (btcdRV64ExecuteOpcodeBase, btcdRV64ExecuteOpcode)) :
    Executes ((j.under 104).under 72) lib := by
  rintro v ⟨_, r, m⟩ ⟨rfl, even, sp, g, args, h⟩
  dsimp only at even sp g args h ⊢
  have deep : j.need + 104 + 72 ≤ v.a.depth := h.area.1
  have top : v.a.top = 48 := h.area.2
  have writes := opening_writes (m := m) v.a.sp (r 1) (r 12)
  have spent := h.framed (rs := cells j.pl v.conds v.room j.ctx.sigVersion) (by omega) writes
  have now := h.touch (area_writes h.frame.held (by omega) top.ge writes)
  have keep : readLE (opening m (v.a.sp - word 72) (r 1) (r 12)) (v.a.sp - word 72) 8 = r 1 := by
    have := puts_new (m := m) (sp := v.a.sp - word 72) (off := 0) (v := r 1)
      (l := [(0, 8, r 1), (0, 8, r 1), (96, 8, r 12)]) rfl
    rwa [show v.a.sp - word 72 + word 0 = v.a.sp - word 72 from BitVec.add_zero _] at this
  refine .block (enters h (own _ _ h.extra) (O.known _ _ h.extra).table (by omega) sp g args.2.1)
    fun ⟨_, r1, m1⟩ ⟨pc1, sp1, g1, keep1, five1, mem1⟩ => ?_
  dsimp only at pc1 sp1 g1 keep1 five1 mem1
  subst pc1 mem1
  generalize opening m (v.a.sp - word 72) (r 1) (r 12) = m1 at spent now keep
  have few : v.st.opCount ≤ 201 := now.holds.count.2
  have extra : j.extra v.I m1 := now.extra
  have code := own _ _ extra
  have table := (O.known _ _ extra).table
  have stage : Stage (ground j v m1) v.a m1 := now.holds.stage now.frame
  have a11 : r1 11 = record btcdRV64OpcodesBase v.op :=
    (keep1 11 (by decide) (by decide)).trans args.2.1
  have args1 : dispatchArgs j.pl.vm (record btcdRV64OpcodesBase v.op) v.data r1 :=
    ⟨(keep1 10 (by decide) (by decide)).trans args.1, a11,
      (keep1 12 (by decide) (by decide)).trans args.2.2.1,
      (keep1 13 (by decide) (by decide)).trans args.2.2.2.1,
      (keep1 14 (by decide) (by decide)).trans args.2.2.2.2⟩
  have thread := g1.trans g
  suffices run : Served j.p lib (Finish ((j.under 104).under 72) v m1 (r 1))
      ⟨btcdRV64ExecuteOpcodeBase + word (first v.op), r1, m1⟩ from run.mono fun t done =>
    ⟨⟨done.1.trans even, done.2.1.trans sp.symm, done.2.2.1.trans g.symm⟩,
      After.prepend spent done.2.2.2⟩
  have reject {e : ScriptError} (rule : fetchRule j.ctx v = .error e) (t : State)
      (done : t.pc = r 1 &&& ~~~1 ∧ t.regs 2 = v.a.sp ∧ t.regs 27 = v.g ∧
        After j v m1 (.error e) (t.regs 10) t.mem) :
      Finish ((j.under 104).under 72) v m1 (r 1) t := by
    refine ⟨done.1, done.2.1, done.2.2.1, ?_⟩
    change After _ v m1 (fetchRule j.ctx v) _ _
    rw [rule]
    exact done.2.2.2
  unfold first
  split
  · rename_i off
    obtain ⟨e, rule⟩ := fetch_disabled (ctx := j.ctx) few off
    exact (names (e := e) (O.error v _ extra) code table stage (by omega) top keep disabled_asks
      disabled_fills disabled_ends (by decide) (by decide) (by unfold InData; decide) (by decide)
      sp1 thread a11 now.enough O.message).mono (reject rule)
  rename_i on
  split
  · rename_i verif
    obtain ⟨e, rule⟩ := fetch_verif (ctx := j.ctx) few verif
    exact (names (e := e) (O.error v _ extra) code table stage (by omega) top keep reserved_asks
      reserved_fills reserved_ends (by decide) (by decide) (by unfold InData; decide) (by decide)
      sp1 thread a11 now.enough O.message).mono (reject rule)
  rename_i free
  have on' : (Opcode.ofByte v.op).isDisabled = false := by simpa using on
  have engine : Engine j.p v.I j.ctx j.pl m1 := now.holds.engine
  have cell : GoOwned j.p j.H v.a v.I (j.pl.vm + 376) 8 m1 :=
    now.holds.owned (j.pl.vm + 376, 8) (by
      change _ ∈ cells j.pl v.conds v.room j.ctx.sigVersion
      simp [cells, openWords])
  by_cases yes : Counts j.ctx v.op
  · have tap : j.pl.tap = 0 := by
      have mode := now.mode
      change Mode m1 j.pl v.op j.ctx.sigVersion at mode
      have pre := yes.1
      revert mode pre
      cases j.ctx.sigVersion
      · exact fun mode _ => mode.1
      · exact fun mode _ => mode.1
      · exact fun _ no => absurd no (by decide)
    have total := (countWith_eq (n := v.st.opCount)).1 yes
    refine .block (counted (vm := j.pl.vm) (op := v.op) (n := v.st.opCount) code.2.2 code.1 args1.1
      engine.read engine.write engine.lined.1 five1 (engine.tap.trans tap) yes.2
      now.holds.count.1 few) fun ⟨_, r2, m2⟩ ⟨pc2, same2, mem2⟩ => ?_
    dsimp only at pc2 same2 mem2
    rw [← countStore_new yes] at mem2
    subst pc2 mem2
    split
    · rename_i eq
      exact exceeds O own now (by rw [total, eq]) (same2.1.trans sp1) (same2.2.1.trans thread)
        ((counted_link now.holds now.frame (by omega) top).trans keep)
    · rename_i ne
      have none : v.data.bytes = [] := now.plain (.inr (by have := yes.2; omega))
      exact tests O own now (by omega) (by rw [none]; decide) on' free (same2.1.trans sp1)
        (same2.2.1.trans thread) (same2.args args1) keep
  · have total := (countWith_eq (n := v.st.opCount)).2 yes
    have same := countStore_same (j := j) (m := m1) yes
    refine .block (uncounted (vm := j.pl.vm) (op := v.op) code.2.2 code.1 args1.1
      engine.read engine.lined.1 five1 ?_) fun ⟨_, r2, m2⟩ ⟨pc2, same2, mem2⟩ => ?_
    · by_cases low : v.op.toNat ≤ 96
      · exact .inr low
      refine .inl ?_
      rw [engine.tap]
      have mode := now.mode
      change Mode m1 j.pl v.op j.ctx.sigVersion at mode
      change ¬(j.ctx.sigVersion.isPreTapscript = true ∧ 96 < v.op.toNat) at yes
      change j.pl.tap ≠ 0
      revert mode yes
      cases j.ctx.sigVersion
      · exact fun _ no => absurd ⟨rfl, by omega⟩ no
      · exact fun _ no => absurd ⟨rfl, by omega⟩ no
      · exact fun mode _ => mode.1
    dsimp only at pc2 same2 mem2
    subst pc2 mem2
    have args2 := same2.args args1
    by_cases long_ : 520 < v.data.bytes.length
    · obtain ⟨e, rule⟩ := fetch_long (ctx := j.ctx) (v := v) long_
      refine .block (long code.2.2 code.1 args2.2.2.2.1 long_
        (lt_of_le_of_lt now.size.1 now.size.2))
        fun ⟨_, r3, m3⟩ ⟨pc3, same3, mem3⟩ => ?_
      dsimp only at pc3 same3 mem3
      subst pc3 mem3
      have b := stage.body (size := 72) (d := j.need) (args := 40) (by omega) rfl top
        fun _ mem => mem
      rw [keep] at b
      exact (fails (e := e) (O.error v _ extra) code b long_fills long_ends (by decide)
        (same3.1.trans (same2.1.trans sp1)) (same3.2.1.trans (same2.2.1.trans thread)) now.enough
        (by have := O.message 0 (by decide); omega)).mono (reject rule)
    · refine .block (short code.2.2 code.1 args2.2.2.2.1 (by omega))
        fun ⟨_, r3, m3⟩ ⟨pc3, same3, mem3⟩ => ?_
      dsimp only at pc3 same3 mem3
      subst pc3 mem3
      have go := tests O own now (by omega) (by omega) on' free
        (same3.1.trans (same2.1.trans sp1)) (same3.2.1.trans (same2.2.1.trans thread))
        (same3.args args2) keep
      rwa [same] at go

end BtcLean.Impl.ISA.RV64.Loop
