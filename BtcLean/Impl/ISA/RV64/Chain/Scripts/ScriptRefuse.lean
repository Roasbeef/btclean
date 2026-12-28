import BtcLean.Impl.ISA.RV64.Chain.Scripts.ScriptRound
import BtcLean.Impl.ISA.RV64.Chain.Scripts.MessageCalls
import BtcLean.Impl.ISA.RV64.Chain.StringOf
import BtcLean.Impl.ISA.RV64.Chain.StringDispose
import BtcLean.Impl.ISA.RV64.Chain.StateInvalid
import BtcLean.Impl.ISA.RV64.Chain.StateInvalid.RefusedState
import BtcLean.Impl.ISA.RV64.Chain.TxEnd

/-!
# The rejection of a script that fails

The function asks for the name of the error, builds the reason and an empty message and records
both in the state with `ValidationState::Invalid`. It returns the three strings and the block of
a long script, and returns false. The flags of a block have none of the flags that are not
mandatory, so the function does not run the check a second time.

Checked claims:

* `leads_scriptRefuse`: the function records the rejection and returns false.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Script (Flags scriptCheck)
open CoreSpend (Data heapLibrary)
open CoreSha (saved)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {V : CoinView p H}
  {K : ScriptCaches p H} {r u : Nat → Word} {cell : Word} {flags : Flags} {tx : Tx}
  {utxos : UtxoSet} {coins : List Coin} {F gone : List (Word × Nat)} {m entry mid heap : Memory}
  {i c n : Nat} {cost : Nat → Nat} {s : State} {bs : List (Word × Nat)} {a : Word}

/-- A string survives a step that returns blocks apart from its own. -/
private theorem StringAt.keeping (h : StringAt p H a n bs mid) {S : List (Word × Nat)}
    (step : Since H gone S c mid heap) (own : H.Owned mid a 32)
    (gap : ∀ q ∈ gone ++ S, Apart q (a, 32)) (away : ∀ q ∈ bs, ∀ g ∈ gone, 0 < g.2 ∧ Apart g q) :
    StringAt p H a n bs heap := by
  obtain ⟨size, d, ptr, place⟩ := h
  have copy : Copy mid heap a a 32 := fun _ lt =>
    step.keeps.byte own (fun q mem => (gap q mem).reads) lt
  refine ⟨by rv_fact, d, by rv_fact, ?_⟩
  rcases place with short | ⟨cap, eq, fit, small, room, nonzero, mine, live, off⟩
  · exact .inl short
  · refine .inr ⟨cap, eq, fit, small, by rv_fact, nonzero, mine,
      step.blocks d _ (by omega) nonzero live fun g mem same => ?_, off⟩
    obtain ⟨pos, apart⟩ := away (d, cap + 1) (by simp [eq]) g mem
    have start : Hits (d, cap + 1) d := by
      rw [Hits, BitVec.sub_self]
      exact Nat.succ_pos _
    refine apart d ?_ start
    rw [Hits, ← same, BitVec.sub_self]
    exact pos

/-- A block of the list of a string is new and in use. -/
private theorem string_blocks (h : StringAt p H a n bs heap) (new : ∀ q ∈ bs, Unused H mid q) :
    ∀ q ∈ bs, 0 < q.2 ∧ H.Owned heap q.1 q.2 ∧ Unused H mid q := fun q mem =>
  ⟨(h.used q mem).1, (h.used q mem).2, new q mem⟩

/-- A string is shorter than the address space. -/
private theorem string_short (h : StringAt p H a n bs mid) : n < 2 ^ 64 := by
  obtain ⟨_, d, _, ⟨_, short, _⟩ | ⟨cap, _, fit, small, _⟩⟩ := h
  · omega
  · unfold largeLimit at small
    omega

/-- The two strings of the state and the mode survive a step that returns older blocks. -/
private theorem record_after {st : Word} {k : Nat} {cs S : List (Word × Nat)} {base : Memory}
    (h : readLE mid st 4 = 1#64 ∧ StringAt p H (st + 8#64) n bs mid ∧
      StringAt p H (st + 40#64) k cs mid) (step : Since H gone S c mid heap)
    (own : H.Owned mid st 72) (gap : ∀ q ∈ gone ++ S, Apart q (st, 72))
    (one : ∀ q ∈ bs, Unused H base q) (two : ∀ q ∈ cs, Unused H base q)
    (old : ∀ q ∈ gone, 0 < q.2 ∧ H.Owned base q.1 q.2) :
    readLE heap st 4 = 1#64 ∧ StringAt p H (st + 8#64) n bs heap ∧
      StringAt p H (st + 40#64) k cs heap := by
  obtain ⟨mode, first, second⟩ := h
  have copy : Copy mid heap st st 72 := fun _ lt =>
    step.keeps.byte own (fun q mem => (gap q mem).reads) lt
  refine ⟨by rv_fact, ?_, ?_⟩
  · exact first.after step (own.field 8 32 (by decide))
      (fun q mem => (gap q mem).mono_right (part_slice (o := 8) (by decide))) one old
  · exact second.after step (own.field 40 32 (by decide))
      (fun q mem => (gap q mem).mono_right (part_slice (o := 40) (by decide))) two old

private theorem mandatory (f : Flags) :
    1962442#64 &&& BitVec.signExtend 64 (Spend.coreFlagWord f) = 0#64 := by
  cases f
  decide +revert +kernel

/-- The function has recorded the rejection and returns false. -/
structure ScriptRefused (p : Permissions) (H : Heap (Data p)) (lib : Library)
    (K : ScriptCaches p H) (cell : Word) (r u : Nat → Word) (flags : Flags) (c : Nat)
    (entry : Memory) (out : State) : Prop where
  /-- The epilogue. -/
  pc : out.pc = coreRV64CheckInputScriptsBase + 1444#64
  /-- The stack pointer. -/
  sp : out.regs 2 = r 2 - 752#64
  /-- The result. -/
  result : out.regs 8 = 0#64
  /-- The registers that the program never touches. -/
  regs : Keeps [3, 4] out.regs u
  /-- The frame. -/
  saved : ScriptSaved p lib cell r flags out.mem
  /-- The read-only memory. -/
  same : Frozen p entry out.mem
  /-- The changes and the cost. -/
  since : Since H [] ((r 11, 72) :: runRanges K r) c entry out.mem
  /-- The caches are in a valid state. -/
  caches : K.holds out.mem
  /-- The state is rejected. -/
  refused : RefusedState p H (r 11) [] entry out.mem

set_option maxRecDepth 65536 in
/-- The function records that a script failed and returns false. -/
theorem leads_scriptRefuse (site : ScriptSite (lib := lib) V K r flags tx utxos coins F m)
    (heaps : lib.Covers (heapLibrary H)) (texts : lib.Covers (textLibrary p))
    (messages : lib.Covers (messageLibrary H)) (code : Linked p CoreBlockRV64.image entry)
    (blank : TextAt p 0xae12e8#64 0 entry) (state : EmptyState p H (r 11) entry)
    (taken : ∀ q ∈ (r 11, 72) :: runRanges K r, H.Owned entry q.1 q.2)
    (failed : ScriptFailed p lib H K cell r flags tx coins cost entry i u s)
    (room : ∃ k, H.room s.mem (k + 11)) :
    Leads p lib s
      (ScriptRefused p H lib K cell r u flags (scriptCost cost (i + 1) + 11) entry) := by
  obtain ⟨pc, w, mm⟩ := s
  have pcEq := failed.pc
  have sp := failed.sp
  have saved := failed.saved
  have since := failed.since
  have same := failed.same
  have caches := failed.caches
  obtain ⟨d, n, copied, short, size⟩ := failed.copied
  dsimp only at pcEq sp saved since same caches size room
  subst pcEq
  have stack := site.stack
  have keep := saved.host.keep
  have code' := saved.code .checkInputScripts
  have mask := saved.mask
  have object := saved.state
  have stackEntry : H.Owned entry (r 2 - 1048576#64) 1048592 := taken _ (.tail _ List.mem_cons_self)
  have stackMm : H.Owned mm (r 2 - 1048576#64) 1048592 := since.owned stackEntry
  have stateMm : H.Owned mm (r 11) 72 := since.owned (taken _ List.mem_cons_self)
  have stateGap : Apart (scriptStack r) (r 11, 72) := site.own.1
  have fresh : EmptyState p H (r 11) mm :=
    state.copied (since.copy (taken _ List.mem_cons_self) (by
      intro q mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact stateGap
      · exact (site.gaps q mem).2.1)) stateMm
  -- The calls change the three strings, the stack below the frame and then the state.
  let N : List (Word × Nat) := [(r 2 - 17136#64, 16384), (r 2 - 480#64, 32), (r 2 - 448#64, 32),
    (r 2 - 304#64, 32)]
  have join {S : List (Word × Nat)} {c d : Nat} {a b e : Memory} (one : Since H [] S c a b)
      (two : Since H [] S d b e) : Since H [] S (c + d) a e :=
    one.trans two (by simp) fun g mem => .inl ⟨g, mem, .refl⟩
  have kept (x : Word) (j : Nat) (part : Part (x, j) (r 2 - 752#64, 752))
      (one : Apart (r 2 - 480#64, 32) (x, j)) (two : Apart (r 2 - 448#64, 32) (x, j))
      (three : Apart (r 2 - 304#64, 32) (x, j)) {c : Nat} {heap : Memory}
      (step : Since H [] ((r 11, 72) :: N) c mm heap) : Copy mm heap x x j := by
    have inStack : Part (x, j) (scriptStack r) := part.trans (by region)
    refine step.copy (taken_part stackMm inStack) fun g mem => ?_
    simp only [N, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl
    · exact stateGap.symm.mono_right inStack
    · exact (show Apart (r 2 - 17136#64, 16384) (r 2 - 752#64, 752) by region).mono_right part
    · exact one
    · exact two
    · exact three
  have frame {c : Nat} {heap : Memory} (step : Since H [] ((r 11, 72) :: N) c mm heap)
      (still : Frozen p mm heap) : ScriptSaved p lib cell r flags heap ∧
        readLE heap (r 2 - 348#64) 4 = BitVec.ofNat 64 (if n ≤ 28 then n else n + 29) ∧
        readLE heap (r 2 - 376#64) 8 = readLE mm (r 2 - 376#64) 8 := by
    have slot (x : Word) (j : Nat) (part : Part (x, j) (r 2 - 752#64, 752))
        (one : Apart (r 2 - 480#64, 32) (x, j)) (two : Apart (r 2 - 448#64, 32) (x, j))
        (three : Apart (r 2 - 304#64, 32) (x, j)) : Copy mm heap x x j :=
      kept x j part one two three step
    refine ⟨saved.copied still
      (slot (r 2 - 736#64) 8 (by region) (by region) (by region) (by region))
      (slot (r 2 - 720#64) 8 (by region) (by region) (by region) (by region))
      (slot (r 2 - 704#64) 8 (by region) (by region) (by region) (by region))
      (slot (r 2 - 644#64) 4 (by region) (by region) (by region) (by region))
      (slot (r 2 - 120#64) 120 (by region) (by region) (by region) (by region)),
      (read_copied (slot (r 2 - 348#64) 4 (by region) (by region) (by region)
        (by region))).trans size,
      read_copied (slot (r 2 - 376#64) 8 (by region) (by region) (by region) (by region))⟩
  have room0 : ∃ k, H.room mm (k + 11) := room
  rv_run code'
  rw [ite_eq_left (mandatory flags)]
  rv_run code'
  have callStack : Owned p.readable p.writable 16 (r 2 - 752#64 - 16384#64, 16384) := by rv_side
  refine leads_handed (leads_message (H := H) messages ?link ?stack ?call) keep
    fun q1 m1 top1 kept1 _ post1 frozen1 => ?_
  case link => rv_side
  case stack => rv_side
  case call =>
    exact
      { object := by rv_side
        taken := taken_part stackMm (by rv_side)
        stackTaken := taken_part stackMm (by rv_side)
        gap := by rv_side
        arguments := .inl rfl
        room := by
          obtain ⟨k, all⟩ := room0
          exact ⟨k + 7, by rwa [Nat.add_assoc]⟩ }
  obtain ⟨step1, n1, bs1, small1, text1, new1⟩ := post1
  try simp only [↓readPut] at top1 kept1 step1 text1
  simp only [↓readPut]
  have at480 : r 2 + 18446744073709551136#64 = r 2 - 480#64 := by
    rw [BitVec.sub_eq_add_neg]; rfl
  rw [at480] at step1 text1
  have in1 : Since H [] N 4 mm m1 := step1.parts
    (List.forall_mem_cons.mpr ⟨⟨(r 2 - 480#64, 32), by simp [N], .refl⟩,
      List.forall_mem_singleton.mpr ⟨(r 2 - 17136#64, 16384), by simp [N],
        by region⟩⟩)
  have still1 : Frozen p mm m1 := frozen1
  have now1 := frame (in1.parts fun g mem => ⟨g, .tail _ mem, .refl⟩) still1
  have code1 := now1.1.code .checkInputScripts
  have stackOne : H.Owned m1 (r 2 - 1048576#64) 1048592 := in1.owned stackMm
  rv_run code1
  have at448 : r 2 + 18446744073709551168#64 = r 2 - 448#64 := by
    rw [BitVec.sub_eq_add_neg]; rfl
  rw [at448, at480]
  refine leads_handed (leads_message (H := H) messages ?link ?stack ?call) keep
    fun q2 m2 top2 kept2 _ post2 frozen2 => ?_
  case link => rv_side
  case stack => rv_side
  case call =>
    exact
      { object := by rv_side
        taken := taken_part stackOne (by rv_side)
        stackTaken := taken_part stackOne (by rv_side)
        gap := by rv_side
        arguments := .inr ⟨rfl, by rv_fact, by rv_side, n1, bs1, small1, text1⟩
        room := by
          obtain ⟨k, all⟩ := room0
          exact ⟨k + 3, in1.room _ (by rwa [Nat.add_assoc])⟩ }
  obtain ⟨step2, n2, bs2, small2, text2, new2⟩ := post2
  try simp only [↓readPut] at top2 kept2 step2 text2
  simp only [↓readPut]
  try rw [at448] at step2 text2
  have in2 : Since H [] N 4 m1 m2 := step2.parts
    (List.forall_mem_cons.mpr ⟨⟨(r 2 - 448#64, 32), by simp [N], .refl⟩,
      List.forall_mem_singleton.mpr ⟨(r 2 - 17136#64, 16384), by simp [N], by region⟩⟩)
  have two := join in1 in2
  have used0 : ∀ q ∈ bs1, H.Owned m1 q.1 q.2 := fun q mem => (text1.used q mem).2
  have used1 : ∀ q ∈ bs1, H.Owned m2 q.1 q.2 := fun q mem => in2.owned (used0 q mem)
  have used2 : ∀ q ∈ bs2, H.Owned m2 q.1 q.2 := fun q mem => (text2.used q mem).2
  have still2 : Frozen p mm m2 := still1.trans frozen2
  have now2 := frame (two.parts fun g mem => ⟨g, .tail _ mem, .refl⟩) still2
  have code2 := now2.1.code .checkInputScripts
  have stackTwo : H.Owned m2 (r 2 - 1048576#64) 1048592 := two.owned stackMm
  rv_run code2
  have at304 : r 2 + 18446744073709551312#64 = r 2 - 304#64 := by
    rw [BitVec.sub_eq_add_neg]; rfl
  rw [at304]
  have blank2 : TextAt p 0xae12e8#64 0 m2 := blank.frozen (same.trans still2)
  have shown2 : Linked p CoreBlockRV64.image m2 := code.frozen (same.trans still2)
  refine leads_handed (leads_stringOf (H := H) (n := 0) now2.1.host shown2 heaps texts ?site)
    keep fun q3 m3 top3 kept3 _ post3 frozen3 => ?_
  case site =>
    exact
      { link := by rv_side
        stack := by rv_side
        object := by rv_side
        stackTaken := taken_part stackTwo (by rv_side)
        taken := taken_part stackTwo (by rv_side)
        gap := by rv_side
        text := blank2
        small := by unfold largeLimit; omega
        room := by
          obtain ⟨k, all⟩ := room0
          refine ⟨k + 2, two.room _ ?_⟩
          rwa [show units (0 + 1) = 1 from rfl, Nat.add_assoc] }
  obtain ⟨step3, bs3, text3, new3⟩ := post3
  try simp only [↓readPut] at top3 kept3 step3 text3
  simp only [↓readPut]
  try rw [at304] at step3 text3
  have in3 : Since H [] N 1 m2 m3 := (step3.parts
    (List.forall_mem_cons.mpr ⟨⟨(r 2 - 304#64, 32), by simp [N], .refl⟩,
      List.forall_mem_singleton.mpr ⟨(r 2 - 17136#64, 16384), by simp [N], by region⟩⟩) :
        Since H [] N (units (0 + 1)) m2 m3)
  have three := join two in3
  have still3 : Frozen p mm m3 := still2.trans frozen3
  have now3 := frame (three.parts fun g mem => ⟨g, .tail _ mem, .refl⟩) still3
  have code3 := now3.1.code .checkInputScripts
  have stackThree : H.Owned m3 (r 2 - 1048576#64) 1048592 := three.owned stackMm
  have object3 := now3.1.state
  rv_run code3
  refine name_regs fun w4 regs4 => ?_
  have w1 : w4 1 = coreRV64CheckInputScriptsBase + 2228#64 := by subst regs4; rfl
  have w2 : w4 2 = r 2 - 752#64 := by subst regs4; rv_fact
  have w10 : w4 10 = r 11 := by subst regs4; rfl
  have w11 : w4 11 = 1#64 := by subst regs4; rfl
  have w12 : w4 12 = r 2 - 448#64 := by subst regs4; exact at448
  have w13 : w4 13 = r 2 - 304#64 := by subst regs4; exact at304
  have regsFour : Keeps CoreSha.saved w4 q3 := by subst regs4; rv_keeps
  clear regs4
  -- The strings and the state at the call.
  have own1 : H.Owned m1 (r 2 - 480#64) 32 := taken_part stackOne (by region)
  have own2 : H.Owned m2 (r 2 - 448#64) 32 := taken_part stackTwo (by region)
  have text1 : StringAt p H (r 2 - 480#64) n1 bs1 m2 := text1.since step2 own1
    (List.forall_mem_cons.mpr ⟨by region, List.forall_mem_singleton.mpr (by region)⟩)
  have text1 : StringAt p H (r 2 - 480#64) n1 bs1 m3 := text1.since step3
    (taken_part stackTwo (by region))
    (List.forall_mem_cons.mpr ⟨by region, List.forall_mem_singleton.mpr (by region)⟩)
  have text2 : StringAt p H (r 2 - 448#64) n2 bs2 m3 := text2.since step3 own2
    (List.forall_mem_cons.mpr ⟨by region, List.forall_mem_singleton.mpr (by region)⟩)
  have fresh3 : EmptyState p H (r 11) m3 := fresh.copied
    (three.copy stateMm (by
      intro g mem
      simp only [N, List.mem_cons, List.not_mem_nil, or_false] at mem
      refine stateGap.mono ?_
      rcases mem with rfl | rfl | rfl | rfl <;> region)) (three.owned stateMm)
  have source (o : Nat) (fits : o + 32 ≤ 72 ∧ o % 8 = 0) (b : Word) (k : Nat)
      (cs : List (Word × Nat)) (inStack : Part (b, 32) (scriptStack r))
      (own : Owned p.readable p.writable 8 (b, 32))
      (empty : readLE m3 (r 11 + BitVec.ofNat 64 o) 8 = r 11 + BitVec.ofNat 64 o + 16#64)
      (string : StringAt p H b k cs m3) (new : ∀ q ∈ cs, Unused H mm q)
      (small : k + 1 ≤ 57344) (above : Apart (r 2 - 752#64 - 4272#64, 4272) (b, 32)) :
      Source p H (r 11 + BitVec.ofNat 64 o) b (r 2 - 752#64 - 4272#64, 4272) k m3 := by
    have object := fresh3.fresh.object
    have part : Part (r 11 + BitVec.ofNat 64 o, 32) (r 11, 72) := Part.at_ (s := (r 11, 72))
      (BitVec.ofNat 64 o) 32 (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
    have below : Part (r 2 - 752#64 - 4272#64, 4272) (scriptStack r) := by region
    have stackGone : H.Owned mm (r 2 - 752#64 - 4272#64) 4272 := taken_part stackMm below
    have stateObject : H.Owned mm (r 11 + BitVec.ofNat 64 o) 32 := stateMm.field o 32 fits.1
    refine
      { object := ⟨⟨?_, object.read.field o 32 fits.1⟩, object.write.field o 32 fits.1⟩
        taken := (three.owned stateMm).field o 32 fits.1
        gap := (stateGap.mono below).mono_right part
        empty := empty
        source := own
        sourceTaken := taken_part stackThree inStack
        sourceGap := ?_
        apart := (stateGap.symm.mono part).mono_right inStack
        string := ⟨cs, string, fun q mem =>
          ⟨((new q mem).apart stackGone).symm, ((new q mem).apart stateObject).symm⟩⟩
        small := small
        room := by
          obtain ⟨j, all⟩ := room0
          exact ⟨j + 1, three.room _ (by rwa [Nat.add_assoc])⟩ }
    · have : (r 11).toNat % 8 = 0 := object.aligned
      have := fits.2
      show (r 11 + BitVec.ofNat 64 o).toNat % 8 = 0
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    · exact above
  -- The blocks of the three strings are older than those of the state.
  have old1 := text1.used
  have old2 := text2.used
  have old3 := text3.used
  refine leads_handed (leads_invalid (H := H) (n := n2) (k := 0) InvalidCopy.tx now3.1.host
    (code.frozen (same.trans still3)) heaps ?site (by rw [w11]; decide))
    keep fun q4 m4 top4 kept4 _ post4 frozen4 => ?_
  case site =>
    exact
      { link := by rw [w1]; rv_side
        stack := by rw [w2]; rv_side
        stackTaken := by rw [w2]; exact taken_part stackThree (by region)
        state := by rw [w10]; exact fresh3.fresh
        gap := by
          rw [w2, w10]
          exact stateGap.mono (by region)
        reason := by
          rw [w2, w10, w12]
          exact source 8 (by decide) (r 2 - 448#64) n2 bs2 (by region) (by rv_side)
            (by
              rw [BitVec.add_assoc]
              exact fresh3.fresh.reason) text2
            (fun q mem => (new2 q mem).since in1) small2 (by region)
        message := by
          rw [w2, w10, w13]
          exact source 40 (by decide) (r 2 - 304#64) 0 bs3 (by region) (by rv_side)
            (by
              rw [BitVec.add_assoc]
              exact fresh3.fresh.message) text3
            (fun q mem => (new3 q mem).since two) (by decide) (by region)
        reasonGap := by
          rw [w10, w12]
          exact stateGap.symm.mono_right (by region)
        messageGap := by
          rw [w10, w13]
          exact stateGap.symm.mono_right (by region)
        room := by
          obtain ⟨k, all⟩ := room0
          exact ⟨k, three.room _ (by rwa [Nat.add_assoc])⟩ }
  obtain ⟨zero, ⟨step4, shortState⟩, rejected⟩ := post4
  rw [w2, w10] at step4
  rw [w10] at shortState
  rw [w10, w11] at rejected
  rw [w2] at top4
  rw [w1]
  have in4 : Since H [] ((r 11, 72) :: N) 2 m3 m4 := step4.parts
    (List.forall_mem_cons.mpr ⟨⟨(r 11, 72), .head _, .refl⟩,
      List.forall_mem_singleton.mpr ⟨(r 2 - 17136#64, 16384), .tail _ (.head _), by region⟩⟩)
  have four := join (three.parts (T := (r 11, 72) :: N) fun g mem => ⟨g, .tail _ mem, .refl⟩) in4
  have still4 : Frozen p mm m4 := still3.trans frozen4
  have now4 := frame four still4
  have code4 := now4.1.code .checkInputScripts
  have stackFour : H.Owned m4 (r 2 - 1048576#64) 1048592 := four.owned stackMm
  have state4 : H.Owned m4 (r 11) 72 := four.owned stateMm
  have later (x : Word) (part : Part (x, 32) (r 2 - 752#64, 752)) :
      ∀ g ∈ [(r 11, 72), (r 2 - 752#64 - 4272#64, 4272)], Apart g (x, 32) :=
    List.forall_mem_cons.mpr ⟨stateGap.symm.mono_right (part.trans (by region)),
      List.forall_mem_singleton.mpr ((show Apart (r 2 - 752#64 - 4272#64, 4272)
        (r 2 - 752#64, 752) by region).mono_right part)⟩
  have text1 : StringAt p H (r 2 - 480#64) n1 bs1 m4 := text1.since step4
    (taken_part stackThree (by region)) (later _ (by region))
  have text2 : StringAt p H (r 2 - 448#64) n2 bs2 m4 := text2.since step4
    (taken_part stackThree (by region)) (later _ (by region))
  have text3 : StringAt p H (r 2 - 304#64) 0 bs3 m4 := text3.since step4
    (taken_part stackThree (by region)) (later _ (by region))
  obtain ⟨n8, n40, cs8, cs40, one, two', new8, new40, cross⟩ := rejected.texts
  have record : readLE m4 (r 11) 4 = 1#64 ∧ StringAt p H (r 11 + 8#64) n8 cs8 m4 ∧
      StringAt p H (r 11 + 40#64) n40 cs40 m4 := ⟨rejected.mode, one, two'⟩
  rv_run code4
  rw [at304]
  have blank4 : Linked p CoreBlockRV64.image m4 := code.frozen (same.trans still4)
  refine leads_handed (leads_dispose (H := H) (n := 0) (bs := bs3) now4.1.host blank4 heaps
    ?link ?stack ?object ?taken ?gap ?text) keep fun q5 m5 top5 kept5 _ step5 frozen5 => ?_
  case link => rv_side
  case stack => rv_side
  case object => rv_side
  case taken => exact taken_part stackFour (by rv_side)
  case gap => rv_side
  case text => exact text3
  try simp only [↓readPut] at top5 kept5 step5
  simp only [↓readPut]
  -- The function returns the three strings, the newest first.
  have fresh1 : ∀ q ∈ bs1, Unused H mm q := new1
  have fresh2 : ∀ q ∈ bs2, Unused H mm q := fun q mem => (new2 q mem).since in1
  have fresh3s : ∀ q ∈ bs3, Unused H mm q := fun q mem => (new3 q mem).since two
  have clear (gs : List (Word × Nat)) (new : ∀ g ∈ gs, Unused H mm g) (x : Word) (j : Nat)
      (own : H.Owned mm x j) (off : Apart (r 2 - 752#64 - 4128#64, 4128) (x, j)) :
      ∀ q ∈ gs ++ [(r 2 - 752#64 - 4128#64, 4128)], Apart q (x, j) := fun q mem =>
    (List.mem_append.mp mem).elim (fun inside => (new q inside).apart own)
      fun last => List.mem_singleton.mp last ▸ off
  have object (x : Word) (part : Part (x, 32) (r 2 - 752#64, 752)) (gs : List (Word × Nat))
      (new : ∀ g ∈ gs, Unused H mm g) :
      ∀ q ∈ gs ++ [(r 2 - 752#64 - 4128#64, 4128)], Apart q (x, 32) :=
    clear gs new x 32 (taken_part stackMm (part.trans (by region)))
      ((show Apart (r 2 - 752#64 - 4128#64, 4128) (r 2 - 752#64, 752) by
        region).mono_right part)
  have stateClear (gs : List (Word × Nat)) (new : ∀ g ∈ gs, Unused H mm g) :
      ∀ q ∈ gs ++ [(r 2 - 752#64 - 4128#64, 4128)], Apart q (r 11, 72) :=
    clear gs new (r 11) 72 stateMm (stateGap.mono (by region))
  have popped {gs : List (Word × Nat)} {a b : Memory}
      (step : Since H gs [(r 2 - 752#64 - 4128#64, 4128)] 0 a b) :
      Since H gs ((r 11, 72) :: N) 0 a b := step.parts
    (List.forall_mem_singleton.mpr ⟨(r 2 - 17136#64, 16384), .tail _ (.head _), by region⟩)
  have five := four.trans (popped step5)
    (fun g mem => ⟨(old3 g mem).1, fresh3s g mem⟩) fun g mem => .inl ⟨g, mem, .refl⟩
  have still5 : Frozen p mm m5 := still4.trans frozen5
  have now5 := frame five still5
  have code5 := now5.1.code .checkInputScripts
  have stackFive : H.Owned m5 (r 2 - 1048576#64) 1048592 := five.owned stackMm
  have text1 : StringAt p H (r 2 - 480#64) n1 bs1 m5 := text1.keeping step5
    (taken_part stackFour (by region)) (object _ (by region) bs3 fresh3s)
    fun q mem g inside => ⟨(old3 g inside).1, (new3 g inside).apart (used1 q mem)⟩
  have text2 : StringAt p H (r 2 - 448#64) n2 bs2 m5 := text2.keeping step5
    (taken_part stackFour (by region)) (object _ (by region) bs3 fresh3s)
    fun q mem g inside => ⟨(old3 g inside).1, (new3 g inside).apart (used2 q mem)⟩
  have record := record_after record step5 state4 (stateClear bs3 fresh3s) new8 new40 old3
  rv_run code5
  rw [at448]
  refine leads_handed (leads_dispose (H := H) (n := n2) (bs := bs2) now5.1.host
    (code.frozen (same.trans still5)) heaps ?link ?stack ?object ?taken ?gap ?text)
    keep fun q6 m6 top6 kept6 _ step6 frozen6 => ?_
  case link => rv_side
  case stack => rv_side
  case object => rv_side
  case taken => exact taken_part stackFive (by rv_side)
  case gap => rv_side
  case text => exact text2
  try simp only [↓readPut] at top6 kept6 step6
  simp only [↓readPut]
  have six := five.trans (popped step6)
    (fun g mem => ⟨(old2 g mem).1, fresh2 g mem⟩) fun g mem => .inl ⟨g, mem, .refl⟩
  have still6 : Frozen p mm m6 := still5.trans frozen6
  have now6 := frame six still6
  have code6 := now6.1.code .checkInputScripts
  have stackSix : H.Owned m6 (r 2 - 1048576#64) 1048592 := six.owned stackMm
  have state5 : H.Owned m5 (r 11) 72 := five.owned stateMm
  have text1 : StringAt p H (r 2 - 480#64) n1 bs1 m6 := text1.keeping step6
    (taken_part stackFive (by region)) (object _ (by region) bs2 fresh2)
    fun q mem g inside => ⟨(old2 g inside).1,
      (new2 g inside).apart (used0 q mem)⟩
  have record := record_after record step6 state5 (stateClear bs2 fresh2) new8 new40 old2
  rv_run code6
  rw [at480]
  refine leads_handed (leads_dispose (H := H) (n := n1) (bs := bs1) now6.1.host
    (code.frozen (same.trans still6)) heaps ?link ?stack ?object ?taken ?gap ?text)
    keep fun q7 m7 top7 kept7 _ step7 frozen7 => ?_
  case link => rv_side
  case stack => rv_side
  case object => rv_side
  case taken => exact taken_part stackSix (by rv_side)
  case gap => rv_side
  case text => exact text1
  try simp only [↓readPut] at top7 kept7 step7
  simp only [↓readPut]
  have seven := six.trans (popped step7)
    (fun g mem => ⟨(old1 g mem).1, fresh1 g mem⟩) fun g mem => .inl ⟨g, mem, .refl⟩
  have still7 : Frozen p mm m7 := still6.trans frozen7
  have now7 := frame seven still7
  have code7 := now7.1.code .checkInputScripts
  have stackSeven : H.Owned m7 (r 2 - 1048576#64) 1048592 := seven.owned stackMm
  have state6 : H.Owned m6 (r 11) 72 := six.owned stateMm
  have record := record_after record step7 state6 (stateClear bs1 fresh1) new8 new40 old1
  rv_run code7
  have at348 : r 2 + 18446744073709551268#64 = r 2 - 348#64 := by
    rw [BitVec.sub_eq_add_neg]; rfl
  obtain ⟨k, hk⟩ : ∃ k, (if n ≤ 28 then n else n + 29) = k := ⟨_, rfl⟩
  have klt : k < 2 ^ 31 := by
    rw [← hk]
    split <;> omega
  have count : (BitVec.ofNat 64 k).toNat = k := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [at348, now7.2.1, hk, sext_word klt, count]
  -- The changes since the start, the caches and the lengths of the two strings.
  have total : Since H [] ((r 11, 72) :: runRanges K r) (scriptCost cost (i + 1) + 11) entry m7 :=
    (since.parts fun g mem => ⟨g, .tail _ mem, .refl⟩).trans
      (seven.parts (T := (r 11, 72) :: runRanges K r)
        (List.forall_mem_cons.mpr ⟨⟨(r 11, 72), .head _, .refl⟩, fun g mem =>
          ⟨scriptStack r, .tail _ (.head _), by
            simp only [N, List.mem_cons, List.not_mem_nil, or_false] at mem
            rcases mem with rfl | rfl | rfl | rfl <;> region⟩⟩))
      (by simp) fun g mem => .inl ⟨g, mem, .refl⟩
  have kTaken : ∀ g ∈ K.ranges, H.Owned entry g.1 g.2 := fun g mem =>
    taken g (.tail _ (.tail _ mem))
  have cachesSeven : K.holds m7 := by
    refine K.after caches still7 fun g mem => seven.copy (since.owned (kTaken g mem)) ?_
    intro q inside
    rcases List.mem_cons.mp inside with rfl | inside
    · exact (site.gaps g mem).2.1.symm
    refine (site.gaps g mem).1.symm.mono ?_
    simp only [N, List.mem_cons, List.not_mem_nil, or_false] at inside
    rcases inside with rfl | rfl | rfl | rfl <;> region
  have short8 : n8 + 1 ≤ 57344 := by
    have bound := shortState.1
    rwa [show r 11 + 16#64 = r 11 + 8#64 + 8#64 by rw [BitVec.add_assoc]; rfl, one.size,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (string_short one)] at bound
  have short40 : n40 + 1 ≤ 57344 := by
    have bound := shortState.2
    rwa [show r 11 + 48#64 = r 11 + 40#64 + 8#64 by rw [BitVec.add_assoc]; rfl, two'.size,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (string_short two')] at bound
  have new : ∀ q ∈ cs8 ++ cs40, Unused H entry q ∧ ∀ f ∈ ([] : List (Word × Nat)),
      Apart f q := fun q mem => by
    have now : Unused H m3 q := (List.mem_append.mp mem).elim (new8 q) (new40 q)
    exact ⟨(now.since three).since since, by simp⟩
  have regsFailed := failed.regs
  dsimp only at regsFailed
  by_cases small : n ≤ 28
  · have same' : k = n := by rw [← hk, ite_eq_left small]
    rw [ite_eq_left (show k ≤ 28 by omega)]
    exact .done
      { pc := rfl
        sp := by dsimp only; rv_fact
        result := by dsimp only; rv_fact
        regs := fun j mem => by
          have two : j = 3 ∨ j = 4 := by simpa using mem
          have old := regsFailed j (by rcases two with rfl | rfl <;> decide)
          dsimp only
          rcases two with rfl | rfl <;> rv_fact
        saved := now7.1
        same := same.trans still7
        since := total
        caches := cachesSeven
        refused :=
          { mode := record.1
            taken := seven.owned stateMm
            texts := ⟨n8, n40, cs8, cs40, record.2.1, record.2.2, short8, short40, new, cross⟩ } }
  · have long : k = n + 29 := by rw [← hk, ite_eq_right small]
    rw [ite_eq_right (show ¬k ≤ 28 by omega)]
    rcases copied with ⟨le, -⟩ | ⟨-, ptr, -, block, unused, nonzero⟩
    · exact absurd le small
    have ptrSeven : readLE m7 (r 2 - 376#64) 8 = d := now7.2.2.trans ptr
    have blockSeven : H.block m7 d n :=
      seven.blocks d n (by omega) nonzero block (by simp)
    rv_run code7
    rv_heap (leads_free (n := n) heaps) with q8 m8 same8 keeps8 release
    have stateSeven : H.Owned m7 (r 11) 72 := seven.owned stateMm
    have blockOwned : H.Owned entry (r 11) 72 := taken _ List.mem_cons_self
    have gone : ∀ q ∈ [(d, n)] ++ [(r 2 - 752#64 - 4096#64, 4096)], Apart q (r 11, 72) :=
      List.forall_mem_cons.mpr ⟨unused.apart blockOwned,
        List.forall_mem_singleton.mpr (stateGap.mono (by region))⟩
    have older : ∀ q ∈ [(d, n)], 0 < q.2 ∧ H.Owned m3 q.1 q.2 :=
      List.forall_mem_singleton.mpr ⟨show 0 < n by omega,
        Heap.block_owned (three.blocks d n (by omega) nonzero block (by simp))⟩
    have record := record_after record (Since.release release) stateSeven gone new8 new40 older
    have released : Since H [(d, n)] ((r 11, 72) :: runRanges K r) 0 m7 m8 :=
      (Since.release release).parts (List.forall_mem_singleton.mpr
        ⟨scriptStack r, .tail _ (.head _), by region⟩)
    have totalFree : Since H [] ((r 11, 72) :: runRanges K r) (scriptCost cost (i + 1) + 11)
        entry m8 :=
      total.trans released
        (List.forall_mem_singleton.mpr ⟨show 0 < n by omega, unused⟩)
        fun g mem => .inl ⟨g, mem, .refl⟩
    have slot (x : Word) (j : Nat) (part : Part (x, j) (r 2 - 752#64, 752)) :
        Copy m7 m8 x x j := by
      have inStack : Part (x, j) (scriptStack r) := part.trans (by region)
      refine keeps_copy keeps8 (taken_part stackSeven inStack) (List.forall_mem_cons.mpr
        ⟨unused.apart (taken_part stackEntry inStack), List.forall_mem_singleton.mpr ?_⟩)
      exact (show Apart (r 2 - 752#64 - 4096#64, 4096) (r 2 - 752#64, 752) by
        region).mono_right part
    have savedEight : ScriptSaved p lib cell r flags m8 :=
      now7.1.copied same8 (slot (r 2 - 736#64) 8 (by region))
        (slot (r 2 - 720#64) 8 (by region)) (slot (r 2 - 704#64) 8 (by region))
        (slot (r 2 - 644#64) 4 (by region)) (slot (r 2 - 120#64) 120 (by region))
    have cachesEight : K.holds m8 := by
      refine K.after cachesSeven same8 fun g mem => ?_
      refine keeps_copy keeps8 (total.owned (kTaken g mem)) (List.forall_mem_cons.mpr
        ⟨unused.apart (kTaken g mem), List.forall_mem_singleton.mpr ?_⟩)
      exact (site.gaps g mem).1.symm.mono (by region)
    have stillEight : Frozen p entry m8 := same.trans still7
    have code8 := savedEight.code .checkInputScripts
    rv_run code8 1444
    exact .done
      { pc := rfl
        sp := by dsimp only; rv_fact
        result := by dsimp only; rv_fact
        regs := fun j mem => by
          have two : j = 3 ∨ j = 4 := by simpa using mem
          have old := regsFailed j (by rcases two with rfl | rfl <;> decide)
          dsimp only
          rcases two with rfl | rfl <;> rv_fact
        saved := savedEight
        same := stillEight
        since := totalFree
        caches := cachesEight
        refused :=
          { mode := record.1
            taken := totalFree.owned blockOwned
            texts := ⟨n8, n40, cs8, cs40, record.2.1, record.2.2, short8, short40, new, cross⟩ } }

end BtcLean.Impl.ISA.RV64.Chain
