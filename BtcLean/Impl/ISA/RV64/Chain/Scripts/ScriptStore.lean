import BtcLean.Impl.ISA.RV64.Chain.Scripts.ScriptLoop
import BtcLean.Impl.ISA.RV64.Chain.Scripts.RunsInsert
import BtcLean.Impl.ISA.RV64.Chain.Go.CopyWords

/-!
# The return when all scripts pass

After the last input the function returns true. With the option to store the result of the whole
transaction, it first copies the key and inserts it into the script cache.

Checked claims:

* `leads_scriptStore`: the function stores the key if it has to, and returns true.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Consensus (InputScriptsPass)
open BtcLean.Script (Flags scriptCheck)
open BtcLean.Impl.ISA.Core.Sha (Buffered)
open CoreSpend (Data)
open CoreSha (saved)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {V : CoinView p H}
  {K : ScriptCaches p H} {r u : Nat → Word} {cell b : Word} {flags : Flags} {tx : Tx}
  {utxos : UtxoSet} {coins : List Coin} {F : List (Word × Nat)} {m start entry mm : Memory}
  {secret : List UInt8} {cost : Nat → Nat} {i : Nat}

set_option maxRecDepth 65536 in
/-- The function returns true when all scripts pass. -/
theorem leads_scriptStore (site : ScriptSite (lib := lib) V K r flags tx utxos coins F m)
    (insert : RunsInsert lib K flags start) (early : Frozen p start entry)
    (loop : ScriptLoop p lib H K cell r flags tx coins b cost entry i u mm)
    (hasher : Buffered mm K.place secret)
    (key : Spells (r 2 - 608#64) (scriptKey secret tx flags) mm)
    (pass : InputScriptsPass (scriptCheck flags) coins tx)
    (clear : Apart (scriptStack r) (K.place, 104))
    (stackTaken : H.Owned mm (r 2 - 1048576#64) 1048592)
    (kTaken : ∀ q ∈ K.ranges, H.Owned mm q.1 q.2) :
    Leads p lib ⟨coreRV64CheckInputScriptsBase + 1438#64, u, mm⟩ fun out =>
      out.pc = coreRV64CheckInputScriptsBase + 1444#64 ∧ out.regs 2 = r 2 - 752#64 ∧
        out.regs 8 = 1#64 ∧ Keeps [3, 4] out.regs r ∧ ScriptSaved p lib cell r flags out.mem ∧
          Frozen p mm out.mem ∧ Since H [] (runRanges K r) 0 mm out.mem ∧ K.holds out.mem := by
  have stack := site.stack
  have saved := loop.saved
  have code := saved.code .checkInputScripts
  have full := saved.full
  have keep := saved.host.keep
  have u2 := loop.u2
  have u18 := loop.u18
  have three := loop.kept 3 (by decide)
  have four := loop.kept 4 (by decide)
  have caches := loop.caches
  rv_run code
  by_cases store : r 15 = 0#64
  · rw [ite_eq_left store]
    rv_run code 1444
    refine .done ⟨rfl, by dsimp only; rv_fact, by dsimp only; rv_fact, fun k mem => ?_, saved,
      .refl, .refl .., caches⟩
    have two : k = 3 ∨ k = 4 := by simpa using mem
    dsimp only
    rcases two with rfl | rfl <;> rv_fact
  · rw [ite_eq_right store]
    rv_run code 1538
    rv_run code
    refine leads_pause (known := fun next => Changes [(r 2 - 688#64, 32)] mm next ∧
      ∀ k < 4, readLE next (r 2 - 688#64 + BitVec.ofNat 64 (8 * k)) 8 =
        readLE mm (r 2 - 608#64 + BitVec.ofNat 64 (8 * k)) 8) ⟨by region, ?_⟩ ?_
    · intro k lt
      interval_cases k <;> rv_fact
    rintro next ⟨stores, words⟩
    have copy : Copy mm next (r 2 - 688#64) (r 2 - 608#64) 32 :=
      BtcLean.Impl.ISA.RV64.Go.copy_words (n := 4) words
    have place : readLE mm (r 2 - 736#64) 8 = K.place := by rw [saved.place, site.place]
    have own : Span p.writable (r 2 - 688#64) 32 :=
      span_at (x := r 2) (At.sub rfl) (At.sub rfl) rfl stack.write
    have inStack : Part (r 2 - 688#64, 32) (scriptStack r) := by region
    have frozen : Frozen p mm next :=
      changes_frozen (p := p) stores (List.forall_mem_singleton.mpr own)
    have cachesNext : K.holds next := K.after caches frozen fun q mem =>
      changes_copy stores (List.forall_mem_singleton.mpr
        ((site.gaps q mem).1.symm.mono inStack))
    have hasherNext : Buffered next K.place secret := hasher.changes stores
      (List.forall_mem_singleton.mpr (clear.mono inStack).reads)
    have spelled : Spells (r 2 - 688#64) (scriptKey secret tx flags) next :=
      key.copied (by rwa [show (scriptKey secret tx flags).length = 32 from
        BtcLean.Sha256.sha256_length _])
    have savedNext : ScriptSaved p lib cell r flags next := by
      have slot (x : Word) (j : Nat) (gap : Apart (r 2 - 688#64, 32) (x, j)) :
          Copy mm next x x j := changes_copy stores (List.forall_mem_singleton.mpr gap)
      exact saved.copied frozen (slot (r 2 - 736#64) 8 (by region))
        (slot (r 2 - 720#64) 8 (by region)) (slot (r 2 - 704#64) 8 (by region))
        (slot (r 2 - 644#64) 4 (by region)) (slot (r 2 - 120#64) 120 (by region))
    have at688 : r 2 + 18446744073709550928#64 = r 2 - 688#64 := by
      rw [BitVec.sub_eq_add_neg]; rfl
    have at736 : r 2 + 18446744073709550880#64 = r 2 - 736#64 := by
      rw [BitVec.sub_eq_add_neg]; rfl
    rw [at688, at736, place]
    refine name_regs fun w regs' => ?_
    have w1 : w 1 = coreRV64CheckInputScriptsBase + 1558#64 := by subst regs'; rfl
    have w2 : w 2 = r 2 - 752#64 := by subst regs'; exact u2
    have w10 : w 10 = K.place + 104#64 := by subst regs'; rfl
    have w11 : w 11 = r 2 - 688#64 := by subst regs'; rfl
    have regsStore : Keeps CoreSha.saved w u := by subst regs'; rv_keeps
    clear regs'
    refine leads_handed (insert (r := w) (m := next) (secret := secret) (tx := tx)
      (coins := coins) ((early.trans loop.same).trans frozen) ?link ?stack ?taken w10 ?shown
      ?text hasherNext cachesNext site.covers pass ?apart) keep
      fun q m2 top kept changes post same => ?_
    case link => rw [w1]; rv_side
    case stack => rw [w2]; rv_side
    case taken =>
      rw [w2]
      exact taken_part ((Since.changes (H := H) stores (List.forall_mem_singleton.mpr
        (taken_part stackTaken inStack))).owned stackTaken) (by region)
    case shown => rw [w11]; rv_side
    case text => rw [w11]; exact spelled
    case apart =>
      rw [w2]
      exact fun x mem => (site.gaps x mem).1.mono_right (by region)
    obtain ⟨step, cachesAfter⟩ := post
    rw [w2] at step top
    rw [w1]
    have stored : Since H [] [(r 2 - 688#64, 32)] 0 mm next :=
      Since.changes stores (List.forall_mem_singleton.mpr (taken_part stackTaken inStack))
    have stackNext : H.Owned next (r 2 - 1048576#64) 1048592 := stored.owned stackTaken
    have total : Since H [] (runRanges K r) 0 mm m2 :=
      (stored.parts (List.forall_mem_singleton.mpr ⟨_, .head _, inStack⟩)).trans
        (step.parts (List.forall_mem_cons.mpr ⟨⟨scriptStack r, .head _, by region⟩,
          fun x mem => ⟨x, .tail _ mem, .refl⟩⟩)) (by simp)
        fun g mem => .inl ⟨g, mem, .refl⟩
    have slot (x : Word) (j : Nat) (part : Part (x, j) (r 2 - 752#64, 752)) :
        Copy next m2 x x j := by
      have inFrame : Part (x, j) (scriptStack r) := part.trans (by region)
      refine step.copy (taken_part stackNext inFrame) (List.forall_mem_cons.mpr
        ⟨?_, fun g mem => (site.gaps g mem).1.mono_right inFrame⟩)
      exact (show Apart (r 2 - 752#64 - 786432#64, 786432) (r 2 - 752#64, 752) by
        region).mono_right part
    have savedLast : ScriptSaved p lib cell r flags m2 :=
      savedNext.copied same (slot (r 2 - 736#64) 8 (by region))
        (slot (r 2 - 720#64) 8 (by region)) (slot (r 2 - 704#64) 8 (by region))
        (slot (r 2 - 644#64) 4 (by region)) (slot (r 2 - 120#64) 120 (by region))
    have codeLast := savedLast.code .checkInputScripts
    have keptLast : Keeps [2, 3, 4] q u := fun k mem => by
      have : k = 2 ∨ k = 3 ∨ k = 4 := by simpa using mem
      rcases this with rfl | rfl | rfl
      · exact top.trans u2.symm
      all_goals exact (kept _ (by decide)).trans (regsStore _ (by decide))
    rv_run codeLast 1444
    refine .done ⟨rfl, by dsimp only; rv_fact, by dsimp only; rv_fact, fun k mem => ?_,
      savedLast, frozen.trans same, total, cachesAfter⟩
    have two : k = 3 ∨ k = 4 := by simpa using mem
    have again := keptLast k (by rcases two with rfl | rfl <;> decide)
    dsimp only
    rcases two with rfl | rfl <;> rv_fact

end BtcLean.Impl.ISA.RV64.Chain
