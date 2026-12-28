import BtcLean.Impl.ISA.RV64.Chain.Scripts.ScriptBuild

/-!
# One round of the loop that checks the scripts

The function calls the check on the object of the input. If the check fails, the function goes to
the rejection. If it passes, the function returns the block of a long script and takes the next
input.

Checked claims:

* `leads_scriptRound`: a round checks one input.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Script (Flags scriptCheck)
open CoreSpend (Data heapLibrary)
open CoreSha (saved)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {V : CoinView p H}
  {K : ScriptCaches p H} {r u w : Nat → Word} {cell b d : Word} {flags : Flags} {tx : Tx}
  {utxos : UtxoSet} {coins : List Coin} {F : List (Word × Nat)} {m start entry mm heap : Memory}
  {i : Nat} {cost : Tx → List Coin → Nat → Nat} {outs : List (List UInt8 × Word)}

/-- The script check of input `i` failed. The object of the check and the block of its script are
still there. -/
structure ScriptFailed (p : Permissions) (lib : Library) (H : Heap (Data p))
    (K : ScriptCaches p H) (cell : Word) (r : Nat → Word) (flags : Flags) (tx : Tx)
    (coins : List Coin) (cost : Nat → Nat) (entry : Memory) (i : Nat) (u : Nat → Word)
    (out : State) : Prop where
  /-- The rejection. -/
  pc : out.pc = coreRV64CheckInputScriptsBase + 2144#64
  /-- The input fails. -/
  fails : scriptCheck flags coins i tx = false
  /-- The stack pointer. -/
  sp : out.regs 2 = r 2 - 752#64
  /-- The registers of the loop. -/
  regs : Keeps [3, 4, 18, 19, 20, 22, 23, 25, 26] out.regs u
  /-- The frame. -/
  saved : ScriptSaved p lib cell r flags out.mem
  /-- The read-only memory. -/
  same : Frozen p entry out.mem
  /-- The changes and the cost. -/
  since : Since H [] (runRanges K r) (scriptCost cost (i + 1)) entry out.mem
  /-- The caches are in a valid state. -/
  caches : K.holds out.mem
  /-- The script of the failed input and its size in the object. -/
  copied : ∃ d n, Copied p H r entry out.mem d n ∧ n ≤ 10000 ∧
    readLE out.mem (r 2 - 348#64) 4 = BitVec.ofNat 64 (if n ≤ 28 then n else n + 29)

set_option maxRecDepth 65536 in
/-- With input `i` checked, the function takes the next input. -/
private theorem leads_scriptNext {c : Nat → Nat} {q : Nat → Word}
    (site : ScriptSite (lib := lib) V K r flags tx utxos coins F m)
    (run : ScriptRun p H K r tx coins b outs m entry)
    (loop : ScriptLoop p lib H K cell r flags tx coins b c entry (i + 1) q heap)
    (lt : i < coins.length) (q9 : q 9 = BitVec.ofNat 64 i) :
    Leads p lib ⟨coreRV64CheckInputScriptsBase + 782#64, q, heap⟩ fun out =>
      ScriptLoop p lib H K cell r flags tx coins b c entry (i + 1) out.regs out.mem ∧
        out.regs 9 = BitVec.ofNat 64 (i + 1) ∧
          if i + 1 = coins.length then out.pc = coreRV64CheckInputScriptsBase + 1438#64
          else out.pc = coreRV64CheckInputScriptsBase + 534#64 ∧
            out.regs 14 = BitVec.ofNat 64 (i + 1) ∧ out.regs 24 = b := by
  have code := loop.saved.code .checkInputScripts
  have framed : Frozen p m heap := run.same.trans loop.same
  have object := site.object.frozen framed
  have words := (site.inverses.frozen framed).words
  have inputC := words.1.1
  have data := site.data
  have ready := run.ready_after loop.since
  have many := site.fit.many
  rw [← run.count] at many
  unfold largeLimit at many
  obtain ⟨begin_, first, limitv, limit, -⟩ := object.inputs.rows
  have header := object.inputs.header.shown
  have u19 := loop.u19
  have u22 := loop.u22
  have first264 := ready.first
  have cancel (a d : Word) : a + d - a = d := by rw [BitVec.add_comm, BitVec.add_sub_cancel]
  have inputs :
      (begin_ + BitVec.ofNat 64 (104 * tx.body.inputs.val.length) - begin_).sshiftRight 3 *
        readLE heap 9417776#64 8 = BitVec.ofNat 64 coins.length := by
    rw [cancel, words.1.2.2, run.count]
    refine count_rows (k := 13) (by decide) ?_
    rw [← run.count]
    omega
  have nat (j : Nat) (le : j ≤ coins.length) : (BitVec.ofNat 64 j).toNat = j := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have next : BitVec.signExtend 64 (BitVec.setWidth 32 (BitVec.ofNat 64 i + 1#64)) =
      BitVec.ofNat 64 (i + 1) := by
    rw [← BitVec.ofNat_add, sext_word (by omega)]
  rv_run code
  rw [next, inputs, up_down (by omega), nat _ lt, nat _ (le_refl _)]
  by_cases done : i + 1 = coins.length
  · rw [ite_eq_left (show coins.length ≤ i + 1 by omega)]
    refine .done ⟨loop.keeps (by dsimp only; rv_keeps), by dsimp only; rv_fact, ?_⟩
    rw [ite_eq_left done]
    rfl
  · rw [ite_eq_right (show ¬coins.length ≤ i + 1 by omega)]
    rv_run code 534
    refine .done ⟨loop.keeps (by dsimp only; rv_keeps), by dsimp only; rv_fact, ?_⟩
    rw [ite_eq_right done]
    exact ⟨rfl, by dsimp only; rv_fact, by dsimp only; rv_fact⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 800000 in
/-- A round checks input `i`. -/
theorem leads_scriptRound (site : ScriptSite (lib := lib) V K r flags tx utxos coins F m)
    (run : ScriptRun p H K r tx coins b outs m entry)
    (check : RunsCheck lib K flags cost start) (early : Frozen p start entry)
    (heaps : lib.Covers (heapLibrary H))
    (loop : ScriptLoop p lib H K cell r flags tx coins b (cost tx coins) entry i u mm)
    (lt : i < coins.length)
    (few : ∀ c ∈ coins, c.output.scriptPubKey.code.val.length ≤ coinScriptLimit)
    (room : ∃ k, H.room entry (k + scriptCost (cost tx coins) coins.length))
    (u9 : u 9 = BitVec.ofNat 64 i) (u14 : u 14 = BitVec.ofNat 64 i) (u24 : u 24 = b) :
    Leads p lib ⟨coreRV64CheckInputScriptsBase + 534#64, u, mm⟩ fun out =>
      ScriptFailed p lib H K cell r flags tx coins (cost tx coins) entry i u out ∨
        ScriptLoop p lib H K cell r flags tx coins b (cost tx coins) entry (i + 1) out.regs
            out.mem ∧ out.regs 9 = BitVec.ofNat 64 (i + 1) ∧
          if i + 1 = coins.length then out.pc = coreRV64CheckInputScriptsBase + 1438#64
          else out.pc = coreRV64CheckInputScriptsBase + 534#64 ∧
            out.regs 14 = BitVec.ofNat 64 (i + 1) ∧ out.regs 24 = b := by
  have stack := site.stack
  have keep := loop.saved.host.keep
  have stackEntry : H.Owned entry (scriptStack r).1 (scriptStack r).2 :=
    run.taken _ (.tail _ List.mem_cons_self)
  have stackMm : H.Owned mm (r 2 - 1048576#64) 1048592 := loop.since.owned stackEntry
  have more : scriptCost (cost tx coins) i + (cost tx coins i + 1) ≤
      scriptCost (cost tx coins) coins.length := scriptCost_mono _ lt
  have left : ∃ k, H.room mm (k + (cost tx coins i + 1)) := by
    obtain ⟨k, all⟩ := room
    refine ⟨k + (scriptCost (cost tx coins) coins.length -
      (scriptCost (cost tx coins) i + (cost tx coins i + 1))), loop.since.room _ ?_⟩
    rwa [show k + (scriptCost (cost tx coins) coins.length -
      (scriptCost (cost tx coins) i + (cost tx coins i + 1))) + (cost tx coins i + 1) +
      scriptCost (cost tx coins) i = k + scriptCost (cost tx coins) coins.length by omega]
  have one : ∃ k, H.room mm (k + 1) := by
    obtain ⟨k, left⟩ := left
    exact ⟨k, room_fewer (n := cost tx coins i) (by
      rwa [Nat.add_assoc, Nat.add_comm 1])⟩
  refine (leads_scriptBuild site run heaps loop lt few one u9 u14 u24).bind
    fun out ⟨d, call⟩ => ?_
  obtain ⟨pc, v, mc⟩ := out
  have pcEq := call.pc
  dsimp only at pcEq
  subst pcEq
  have room' : ∃ k, H.room mc (k + cost tx coins i) := by
    obtain ⟨k, left⟩ := left
    exact ⟨k, call.since.room _ (by rwa [Nat.add_assoc])⟩
  have frozenCall : Frozen p start mc := (early.trans loop.same).trans call.same
  refine leads_handed (check frozenCall call.site room') keep
    fun q fin top kept changes post same => ?_
  obtain ⟨answer, checked, caches⟩ := post
  have ra := call.ra
  have a0 := call.a0
  have sp := call.sp
  dsimp only at ra a0 sp answer checked
  rw [ra]
  have q2 : q 2 = r 2 - 752#64 := top.trans sp
  have qKept : Keeps [3, 4, 9, 18, 19, 20, 22, 23, 25, 26] q u := fun k mem =>
    (kept k (by revert mem; revert k; decide)).trans (call.regs k mem)
  have stackMc : H.Owned mc (r 2 - 1048576#64) 1048592 := call.since.owned stackMm
  -- The check changes only its stack, the error code and the caches.
  have inRun : ∀ g ∈ scriptCheckRanges K v, ∃ t ∈ runRanges K r, Part g t := by
    intro g mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨_, .head _, by rw [sp]; region⟩
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨_, .head _, by rw [a0]; region⟩
    · exact ⟨g, .tail _ mem, .refl⟩
  have checkedRun : Since H [] (runRanges K r) (cost tx coins i) mc fin := checked.parts inRun
  have builtRun : Since H [] (runRanges K r) 1 mm mc :=
    call.since.parts (List.forall_mem_singleton.mpr ⟨_, .head _, .refl⟩)
  have round : Since H [] (runRanges K r) (1 + cost tx coins i) mm fin :=
    builtRun.trans checkedRun (by simp) fun g mem => .inl ⟨g, mem, .refl⟩
  have upToFin : Since H [] (runRanges K r) (scriptCost (cost tx coins) (i + 1)) entry fin := by
    have := loop.since.trans round (by simp) fun g mem => .inl ⟨g, mem, .refl⟩
    rwa [Nat.add_comm 1] at this
  have kTaken : ∀ g ∈ K.ranges, H.Owned mm g.1 g.2 := fun g mem =>
    loop.since.owned (run.taken g (.tail _ (.tail _ mem)))
  -- The frame is apart from all that the check changes.
  have slot (x : Word) (j : Nat) (part : Part (x, j) (r 2 - 752#64, 752))
      (other : Apart (r 2 - 324#64, 4) (x, j)) : Copy mc fin x x j := by
    have inStack : Part (x, j) (scriptStack r) := part.trans (by region)
    refine checked.copy (taken_part stackMc inStack) fun g mem => ?_
    rcases List.mem_cons.mp mem with rfl | mem
    · rw [sp]
      exact (show Apart (r 2 - 752#64 - 786432#64, 786432) (r 2 - 752#64, 752) by
        region).mono_right part
    rcases List.mem_cons.mp mem with rfl | mem
    · rw [a0, show r 2 - 384#64 + 60#64 = r 2 - 324#64 by
        rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl]
      exact other
    · exact (site.gaps g mem).1.mono_right inStack
  have savedFin : ScriptSaved p lib cell r flags fin :=
    call.saved.copied same (slot (r 2 - 736#64) 8 (by region) (by region))
      (slot (r 2 - 720#64) 8 (by region) (by region))
      (slot (r 2 - 704#64) 8 (by region) (by region))
      (slot (r 2 - 644#64) 4 (by region) (by region))
      (slot (r 2 - 120#64) 120 (by region) (by region))
  have maskFin : readLE fin (r 2 - 712#64) 8 = 0x0fffffffffffffff#64 :=
    (read_copied (slot (r 2 - 712#64) 8 (by region) (by region))).trans call.mask
  have checkFin : readLE fin (r 2 - 728#64) 8 = r 2 - 384#64 :=
    (read_copied (slot (r 2 - 728#64) 8 (by region) (by region))).trans call.check
  have size := call.site.script.size
  dsimp only at size
  rw [a0] at size
  have sizeFin : readLE fin (r 2 - 348#64) 4 = BitVec.ofNat 64
      (if coins[i].output.scriptPubKey.code.val.length ≤ 28 then
        coins[i].output.scriptPubKey.code.val.length
      else coins[i].output.scriptPubKey.code.val.length + 29) := by
    rw [show r 2 - 384#64 + 8#64 + 28#64 = r 2 - 348#64 by
      rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_assoc]
      rfl] at size
    exact (read_copied (slot (r 2 - 348#64) 4 (by region) (by region))).trans size
  have codeFin := savedFin.code .checkInputScripts
  have short : coins[i].output.scriptPubKey.code.val.length ≤ 10000 :=
    few _ (List.getElem_mem lt)
  obtain ⟨n, hn⟩ : ∃ n, coins[i].output.scriptPubKey.code.val.length = n := ⟨_, rfl⟩
  rw [hn] at sizeFin short
  have framed : Frozen p entry fin := (loop.same.trans call.same).trans same
  by_cases passes : scriptCheck flags coins i tx = true
  swap
  · have zero : q 10 = 0#64 := by
      rw [answer]
      exact ite_eq_right passes
    rv_run codeFin
    rw [show (if scriptCheck flags coins i tx = true then (1#64 : Word) else 0#64) = 0#64 by
      exact ite_eq_right passes, ite_eq_left rfl]
    refine .done (.inl
      { pc := rfl
        fails := Bool.not_eq_true _ ▸ passes
        sp := by dsimp only; rv_fact
        regs := fun k mem => by
          dsimp only
          exact qKept k (by revert mem; revert k; decide)
        saved := savedFin
        same := framed
        since := upToFin
        caches := caches
        copied := ⟨d, n, ?_, short, sizeFin⟩ })
    have copied := call.copied
    rw [hn] at copied
    rcases copied with low | ⟨long, ptr, own, block, fresh, nonzero⟩
    · exact .inl low
    · exact .inr ⟨long, (read_copied (slot (r 2 - 376#64) 8 (by region) (by region))).trans ptr,
        own, checked.blocks d n (by omega) nonzero block (by simp), fresh.since loop.since,
        nonzero⟩
  · have answered : q 10 = 1#64 := by
      rw [answer]
      exact ite_eq_left passes
    have u18 := loop.u18
    have u19 := loop.u19
    have u20 := loop.u20
    have u22 := loop.u22
    have u23 := loop.u23
    have u25 := loop.u25
    have u26 := loop.u26
    have reg (j : Nat) (mem : j ∈ [3, 4, 9, 18, 19, 20, 22, 23, 25, 26]) : q j = u j := qKept j mem
    have next : ScriptLoop p lib H K cell r flags tx coins b (cost tx coins) entry (i + 1) q
        fin :=
      { u2 := q2
        u18 := (reg 18 (by decide)).trans u18
        u19 := (reg 19 (by decide)).trans u19
        u20 := (reg 20 (by decide)).trans u20
        u22 := (reg 22 (by decide)).trans u22
        u23 := (reg 23 (by decide)).trans u23
        u25 := (reg 25 (by decide)).trans u25
        u26 := (reg 26 (by decide)).trans u26
        kept := fun k mem => (reg k (by revert mem; revert k; decide)).trans (loop.kept k mem)
        mask := maskFin
        check := checkFin
        key := fun o lt =>
          (slot (r 2 - 608#64) 32 (by region) (by region) o lt).trans
            ((call.key o lt).trans (loop.key o lt))
        saved := savedFin
        same := framed
        since := upToFin
        caches := caches
        good := fun j less => by
          rcases Nat.lt_succ_iff_lt_or_eq.mp less with old | rfl
          · exact loop.good j old
          · exact passes }
    have q9 : q 9 = BitVec.ofNat 64 i := (reg 9 (by decide)).trans u9
    have q20 : q 20 = 28#64 := (reg 20 (by decide)).trans u20
    obtain ⟨k, hk⟩ : ∃ k, (if n ≤ 28 then n else n + 29) = k := ⟨_, rfl⟩
    have klt : k < 2 ^ 31 := by
      rw [← hk]
      split <;> omega
    rw [hk] at sizeFin
    have count : (BitVec.ofNat 64 k).toNat = k := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have copied := call.copied
    rw [hn] at copied
    rv_run codeFin
    rw [show (if scriptCheck flags coins i tx = true then (1#64 : Word) else 0#64) = 1#64 by
      exact ite_eq_left passes, ite_eq_right (show (1#64 : Word) ≠ 0#64 by decide)]
    rv_run codeFin 882
    rw [sext_word klt]
    rv_run codeFin 782 886
    rw [show v 20 = 28#64 from (call.regs 20 (by decide)).trans u20,
      show (28#64 : Word).toNat = 28 from rfl]
    by_cases small : n ≤ 28
    · have same' : k = n := by rw [← hk, ite_eq_left small]
      rw [ite_eq_left (show (BitVec.ofNat 64 k).toNat ≤ 28 by omega)]
      exact (leads_scriptNext site run (q := Btcd.RiscV.put q 15 (BitVec.ofNat 64 k))
        (next.keeps (by rv_keeps)) lt q9).mono fun out back => Or.inr back
    · have long : k = n + 29 := by rw [← hk, ite_eq_right small]
      rw [ite_eq_right (show ¬(BitVec.ofNat 64 k).toNat ≤ 28 by omega)]
      rcases copied with ⟨le, -⟩ | ⟨-, ptr, -, block, fresh, nonzero⟩
      · exact absurd le small
      have ptrFin : readLE fin (r 2 - 376#64) 8 = d :=
        (read_copied (slot (r 2 - 376#64) 8 (by region) (by region))).trans ptr
      have blockFin : H.block fin d n :=
        checked.blocks d n (by omega) nonzero block (by simp)
      rv_run codeFin
      rv_heap (leads_free (n := n) heaps) with q3 fin2 same2 keeps2 release
      -- The block of the copy is apart from all that was in use before the round.
      have stackFin : H.Owned fin (r 2 - 1048576#64) 1048592 := checked.owned stackMc
      have slotFree (x : Word) (j : Nat) (part : Part (x, j) (r 2 - 752#64, 752)) :
          Copy fin fin2 x x j := by
        have inStack : Part (x, j) (scriptStack r) := part.trans (by region)
        refine keeps_copy keeps2 (taken_part stackFin inStack) (List.forall_mem_cons.mpr
          ⟨fresh.apart (taken_part stackMm inStack), List.forall_mem_singleton.mpr ?_⟩)
        exact (show Apart (r 2 - 752#64 - 4096#64, 4096) (r 2 - 752#64, 752) by
          region).mono_right part
      have savedFree : ScriptSaved p lib cell r flags fin2 :=
        savedFin.copied same2 (slotFree (r 2 - 736#64) 8 (by region))
          (slotFree (r 2 - 720#64) 8 (by region)) (slotFree (r 2 - 704#64) 8 (by region))
          (slotFree (r 2 - 644#64) 4 (by region)) (slotFree (r 2 - 120#64) 120 (by region))
      have released : Since H [(d, n)] (runRanges K r) 0 fin fin2 :=
        (Since.release release).parts (List.forall_mem_singleton.mpr ⟨_, .head _, by region⟩)
      have upToFree : Since H [] (runRanges K r) (scriptCost (cost tx coins) (i + 1)) entry
          fin2 :=
        upToFin.trans released
          (List.forall_mem_singleton.mpr ⟨show 0 < n by omega, fresh.since loop.since⟩)
          fun g mem => .inl ⟨g, mem, .refl⟩
      have cachesFree : K.holds fin2 := by
        refine K.after caches same2 fun g mem => ?_
        refine keeps_copy keeps2 (round.owned (kTaken g mem)) (List.forall_mem_cons.mpr
          ⟨fresh.apart (kTaken g mem), List.forall_mem_singleton.mpr ?_⟩)
        exact ((site.gaps g mem).1.mono_right
          (show Part (r 2 - 752#64 - 4096#64, 4096) (scriptStack r) by region)).symm
      have regsOld : Keeps [2, 3, 4, 9, 18, 19, 20, 22, 23, 25, 26] q3 q := by rv_keeps
      have regsFree : Keeps [2, 3, 4, 18, 19, 20, 22, 23, 25, 26] q3 q := fun k mem =>
        regsOld k (by revert mem; revert k; decide)
      have q9' : q3 9 = BitVec.ofNat 64 i := (regsOld 9 (by decide)).trans q9
      have after : ScriptLoop p lib H K cell r flags tx coins b (cost tx coins) entry (i + 1) q3
          fin2 :=
        { next.keeps regsFree with
          mask := (read_copied (slotFree (r 2 - 712#64) 8 (by region))).trans maskFin
          check := (read_copied (slotFree (r 2 - 728#64) 8 (by region))).trans checkFin
          key := fun o lt => (slotFree (r 2 - 608#64) 32 (by region) o lt).trans (next.key o lt)
          saved := savedFree
          same := framed
          since := upToFree
          caches := cachesFree }
      clear next
      rv_run codeFin 782
      exact (leads_scriptNext site run (after.keeps (by rv_keeps)) lt q9').mono
        fun out back => Or.inr back

end BtcLean.Impl.ISA.RV64.Chain
