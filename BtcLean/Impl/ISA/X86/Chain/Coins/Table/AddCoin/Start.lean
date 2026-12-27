import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.AddCoin.Spendable
import BtcLean.Impl.ISA.RV64.Chain.ScriptSizes
import BtcLean.Impl.ISA.RV64.WideCounts
import BtcLean.Impl.ISA.X86.Chain.Coins.Table.AddCoin.Frame
import BtcLean.Impl.ISA.X86.Chain.Coins.Table.AddCoin.Site
import BtcLean.Impl.ISA.X86.Chain.Reached

/-!
# The start of `AddCoin` on x86-64

The function saves its registers. It does nothing for a coin with an unspendable script.

Checked claims:

* `storeStart`: the first part of the function, with the test of the script.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (CacheShape CoinBase Spells changes_copy changes_frozen copy_slice
  first_byte fixed_copy mem_block owned_slice part_slice spendable_iff taken_part)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {B : CoinBase (user p) H}
  {v w fs d : Word} {coins under : UtxoSet} {s : CacheShape} {G : List (Word × Nat)}
  {o : OutPoint} {c : Coin} {r u : Nat → Word} {f : Flags} {m heap : Memory}

/-- The function has its frame. It has changed only the stack. -/
abbrev StoreOpened (p : Permissions) (lib : Library) (H : Heap (UserData p)) (fs : Word)
    (r : Nat → Word) (m : Memory) (u : Nat → Word) (heap : Memory) : Prop :=
  StoreFrame p lib H fs r u m heap ∧ Changes [(r 4 - 4504#64, 4504)] m heap

set_option maxRecDepth 65536 in
/-- The first part of the function. -/
theorem storeStart (site : StoreSite p lib H B v coins s w under G o c d fs r m) :
    Leads p lib ⟨coreAMD64AddCoinBase, r, f, m, fs⟩ fun t =>
      c.isSpendable = true ∧ Reached (coreAMD64AddCoinBase + 82#64) fs (fun u heap =>
        StoreOpened p lib H fs r m u heap ∧ u 12 = v ∧ u 13 = r 6 ∧ u 5 = r 2 ∧
          u 14 = ((r 1).setWidth 32).setWidth 64) t ∨
      c.isSpendable = false ∧
        Reached (coreAMD64AddCoinBase + 464#64) fs (StoreOpened p lib H fs r m) t := by
  have setting := site.setting
  have df := site.df
  have host := setting.host
  have guard := host.guard
  have guardFixed := host.guardFixed
  have top := site.top
  have view := site.view
  have object := site.object
  have stack : Owned (reads p) (writes p) 16 (r 4 - 4504#64, 4504) := site.stack
  have own := object.object
  have value := object.value
  have unspent := object.unspent
  have size := object.script.size
  rw [BitVec.add_assoc] at size
  change readLE m (r 2 + 36#64) 4 = _ at size
  have read : RV64.Span (reads p) (r 2) 48 := own.read
  have r0 : RV64.Span (reads p) (r 2) 8 := by
    have := (owned_slice own (o := 0) (k := 8) (by omega)).read
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using this
  have r8 : RV64.Span (reads p) (r 2 + 8#64) 8 :=
    (owned_slice own (o := 8) (k := 8) (by omega)).read
  have b8 : RV64.Span (reads p) (r 2 + 8#64) 1 :=
    (owned_slice own (o := 8) (k := 1) (by omega)).read
  have r36 : RV64.Span (reads p) (r 2 + 36#64) 4 :=
    (owned_slice own (o := 36) (k := 4) (by omega)).read
  have amount : readLE m (r 2) 8 ≠ 18446744073709551615#64 := value ▸ unspent
  have small := site.small
  have code' := setting.code .addCoin
  have back0 : Apart (r 4 - 64#64, 64) (r 4, 8) := by
    have := stack.read
    region
  have objectOff : Apart (r 4 - 4504#64, 4512) (r 2, 48) :=
    site.apart _ (List.mem_append_right _ (.head _))
  have low : Part (r 4 - 64#64, 64) (r 4 - 4504#64, 4512) := by
    have := stack.read
    region
  x_run code'
  have pushed : Changes [(r 4 - 64#64, 64)] m (Btcd.RiscV.storeLE 8 (Btcd.RiscV.storeLE 8
      (Btcd.RiscV.storeLE 8 (Btcd.RiscV.storeLE 8 (Btcd.RiscV.storeLE 8 (Btcd.RiscV.storeLE 8
      (Btcd.RiscV.storeLE 8 m (r 4 + 18446744073709551608#64) (r 15))
      (r 4 + 18446744073709551600#64) (r 14)) (r 4 + 18446744073709551592#64) (r 13))
      (r 4 + 18446744073709551584#64) (r 12)) (r 4 + 18446744073709551576#64) (r 5))
      (r 4 + 18446744073709551568#64) (r 3))
      (r 4 + 18446744073709551552#64) (readLE m (fs + 40#64) 8)) := by region
  have saves : ∀ mid : Memory, mid = Btcd.RiscV.storeLE 8 (Btcd.RiscV.storeLE 8
      (Btcd.RiscV.storeLE 8 (Btcd.RiscV.storeLE 8 (Btcd.RiscV.storeLE 8 (Btcd.RiscV.storeLE 8
      (Btcd.RiscV.storeLE 8 m (r 4 + 18446744073709551608#64) (r 15))
      (r 4 + 18446744073709551600#64) (r 14)) (r 4 + 18446744073709551592#64) (r 13))
      (r 4 + 18446744073709551584#64) (r 12)) (r 4 + 18446744073709551576#64) (r 5))
      (r 4 + 18446744073709551568#64) (r 3))
      (r 4 + 18446744073709551552#64) (readLE m (fs + 40#64) 8) →
      readLE mid (r 4 - 8#64) 8 = r 15 ∧ readLE mid (r 4 - 16#64) 8 = r 14 ∧
        readLE mid (r 4 - 24#64) 8 = r 13 ∧ readLE mid (r 4 - 32#64) 8 = r 12 ∧
        readLE mid (r 4 - 40#64) 8 = r 5 ∧ readLE mid (r 4 - 48#64) 8 = r 3 ∧
        readLE mid (r 4 - 64#64) 8 = readLE m (fs + 40#64) 8 := fun mid eq => by
    subst eq
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> x_fact
  generalize eq : Btcd.RiscV.storeLE 8 (Btcd.RiscV.storeLE 8
      (Btcd.RiscV.storeLE 8 (Btcd.RiscV.storeLE 8 (Btcd.RiscV.storeLE 8 (Btcd.RiscV.storeLE 8
      (Btcd.RiscV.storeLE 8 m (r 4 + 18446744073709551608#64) (r 15))
      (r 4 + 18446744073709551600#64) (r 14)) (r 4 + 18446744073709551592#64) (r 13))
      (r 4 + 18446744073709551584#64) (r 12)) (r 4 + 18446744073709551576#64) (r 5))
      (r 4 + 18446744073709551568#64) (r 3))
      (r 4 + 18446744073709551552#64) (readLE m (fs + 40#64) 8) = mid at pushed ⊢
  obtain ⟨s15, s14, s13, s12, s5, s3, sg⟩ := saves mid eq.symm
  clear saves eq
  have still : Frozen (user p) m mid := changes_frozen (p := user p) pushed
    (by simpa using by region)
  have same : Copy m mid (r 2) (r 2) 48 := changes_copy pushed
    (List.forall_mem_singleton.mpr (objectOff.mono low))
  have back : readLE mid (r 4) 8 = readLE m (r 4) 8 :=
    read_copied (changes_copy pushed (List.forall_mem_singleton.mpr back0))
  have guardNow : readLE mid (fs + 40#64) 8 = readLE m (fs + 40#64) 8 :=
    read_copied (fixed_copy (p := user p) still guardFixed)
  have value' : readLE mid (r 2) 8 = c.output.value.toBitVec := by
    have copy := copy_slice same (o := 0) (k := 8) (by omega)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at copy
    exact (read_copied copy).trans value
  have size' : readLE mid (r 2 + 36#64) 4 = readLE m (r 2 + 36#64) 4 :=
    read_copied (copy_slice same (o := 36) (k := 4) (by omega))
  have frame : ∀ q : Nat → Word, Forward q → q 4 = r 4 - 136#64 →
      StoreOpened p lib H fs r m q mid := fun q dfq q4 =>
    ⟨⟨site.setting.frozen still, dfq, q4, back, s15, s14, s13, s12, s5, s3,
      sg.trans guardNow.symm⟩, pushed.parts (List.forall_mem_singleton.mpr ⟨_, .head _, by
        have := stack.read
        region⟩)⟩
  have code'' := (site.setting.code.frozen still) .addCoin
  rw [ite_eq_right (value' ▸ unspent)]
  x_run code''
  have word : ∀ n : Nat, n < 2 ^ 31 →
      ((BitVec.ofNat 64 n).setWidth 32).toNat = n := fun n lt => by
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  have spend := spendable_iff (c := c)
  have script := object.script
  have text : ∀ (len : Nat), len = c.output.scriptPubKey.code.val.length →
      Apart (r 4 - 4504#64, 4512) (d, len) ∨ d = r 2 + 8#64 ∧ len ≤ 28 := fun len eq => by
    subst eq
    rcases script.place with ⟨short, at_⟩ | ⟨long, -⟩
    · exact .inr ⟨at_, short⟩
    · exact .inl (site.block _ (mem_block.mpr ⟨long, rfl⟩) _
        (List.mem_append_right _ (.head _)))
  have spells : Spells d c.output.scriptPubKey.code.val mid := by
    refine script.same.copied ?_
    rcases text _ rfl with gap | ⟨at_, short⟩
    · exact changes_copy pushed (List.forall_mem_singleton.mpr (gap.mono low))
    · rw [at_]
      exact copy_slice same (o := 8) (by omega)
  have head := first_byte spells
  have opened : ∀ q : Nat → Word, q 4 = r 4 - 136#64 → q 12 = v → q 13 = r 6 → q 5 = r 2 →
      q 14 = BitVec.setWidth 64 (BitVec.setWidth 32 (r 1)) → Forward q →
      c.output.scriptPubKey.code.val.head? ≠ some 0x6a →
      c.output.scriptPubKey.code.val.length ≤ 10000 →
      ∀ g : Flags, Leads p lib ⟨coreAMD64AddCoinBase + 82#64, q, g, mid, fs⟩ fun t =>
        c.isSpendable = true ∧ Reached (coreAMD64AddCoinBase + 82#64) fs (fun u heap =>
          StoreOpened p lib H fs r m u heap ∧ u 12 = v ∧ u 13 = r 6 ∧ u 5 = r 2 ∧
            u 14 = ((r 1).setWidth 32).setWidth 64) t ∨
        c.isSpendable = false ∧
          Reached (coreAMD64AddCoinBase + 464#64) fs (StoreOpened p lib H fs r m) t :=
    fun q q4 q12 q13 q5 q14 dfq one two g => .done (.inl
      ⟨spend.mpr ⟨one, two⟩, rfl, rfl, frame q dfq q4, q12, q13, q5, q14⟩)
  have left : ∀ q : Nat → Word, q 4 = r 4 - 136#64 → Forward q →
      (c.output.scriptPubKey.code.val.head? = some 0x6a ∨
        10000 < c.output.scriptPubKey.code.val.length) →
      ∀ g : Flags, Leads p lib ⟨coreAMD64AddCoinBase + 464#64, q, g, mid, fs⟩ fun t =>
        c.isSpendable = true ∧ Reached (coreAMD64AddCoinBase + 82#64) fs (fun u heap =>
          StoreOpened p lib H fs r m u heap ∧ u 12 = v ∧ u 13 = r 6 ∧ u 5 = r 2 ∧
            u 14 = ((r 1).setWidth 32).setWidth 64) t ∨
        c.isSpendable = false ∧
          Reached (coreAMD64AddCoinBase + 464#64) fs (StoreOpened p lib H fs r m) t :=
    fun q q4 dfq bad g => .done (.inr ⟨by
      rw [← Bool.not_eq_true, spend]
      rintro ⟨one, two⟩
      exact bad.elim one fun h => absurd two (Nat.not_le.mpr h), rfl, rfl, frame q dfq q4⟩)
  have narrow (x : Memory) (a : Word) : (readLE x a 1).setWidth 8 = 106#8 ↔
      readLE x a 1 = 106#64 := by
    refine ⟨fun eq => ?_, fun eq => by rw [eq]; rfl⟩
    rw [← clip_byte x a, BitVec.ushiftRight_zero, eq]
    rfl
  by_cases short : c.output.scriptPubKey.code.val.length ≤ 28
  · rw [ite_eq_left short, word _ (by omega), ite_eq_right (by omega)]
    x_run code''
    by_cases empty : c.output.scriptPubKey.code.val.length = 0
    · rw [ite_eq_left (by rw [empty]; rfl)]
      refine opened _ (by x_fact) (by x_fact) (by x_fact) (by x_fact) (by x_fact)
        (by simpa [Forward, put] using df) ?_ (by omega) _
      rw [List.length_eq_zero_iff.mp empty]
      simp
    have pos : 0 < c.output.scriptPubKey.code.val.length := by omega
    have at_ : d = r 2 + 8#64 := (script.place.resolve_right fun h => absurd h.1 (by omega)).2
    have some : BitVec.setWidth 32 (BitVec.ofNat 64 c.output.scriptPubKey.code.val.length) ≠
        0#32 := fun eq => empty (by
      have := congrArg BitVec.toNat eq
      rwa [word _ (by omega)] at this)
    rw [ite_eq_right some]
    x_run code''
    have first : readLE m (r 2 + 8#64) 1 = readLE mid d 1 := by
      rw [at_]
      exact (read_copied (copy_slice same (o := 8) (k := 1) (by omega))).symm
    rw [first]
    simp only [narrow, head pos]
    by_cases ret : c.output.scriptPubKey.code.val.head? = .some 0x6a
    · rw [ite_eq_left ret]
      exact left _ (by x_fact) (by simpa [Forward, put] using df) (.inl ret) _
    · rw [ite_eq_right ret]
      exact opened _ (by x_fact) (by x_fact) (by x_fact) (by x_fact) (by x_fact)
        (by simpa [Forward, put] using df) ret (by omega) _
  · have long : 28 < c.output.scriptPubKey.code.val.length := by omega
    have ptr : readLE mid (r 2 + 8#64) 8 = d := by
      have copy := copy_slice same (o := 8) (k := 8) (by omega)
      exact (read_copied copy).trans
        (script.place.resolve_left fun h => absurd h.1 short).2.1
    rw [ite_eq_right short, word _ (by omega), ite_eq_left (by omega)]
    x_run code''
    have other : BitVec.setWidth 32 (BitVec.ofNat 64 (c.output.scriptPubKey.code.val.length + 29)) ≠
        29#32 := fun eq => by
      have := congrArg BitVec.toNat eq
      rw [word _ (by omega)] at this
      change _ = 29 at this
      omega
    have byte : RV64.Span (reads p) d 1 := by
      rcases script.place with ⟨le, -⟩ | ⟨-, -, own, -⟩
      · omega
      · have := (owned_slice own (o := 0) (k := 1) (by omega)).read
        simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using this
    have ptr0 : readLE m (r 2 + 8#64) 8 = d :=
      (script.place.resolve_left fun h => absurd h.1 short).2.1
    have pos : 0 < c.output.scriptPubKey.code.val.length := by omega
    rw [ite_eq_right other]
    x_run code''
    simp only [narrow, head pos]
    by_cases ret : c.output.scriptPubKey.code.val.head? = .some 0x6a
    · rw [ite_eq_left ret]
      exact left _ (by x_fact) (by simpa [Forward, put] using df) (.inl ret) _
    · rw [ite_eq_right ret]
      x_run code''
      have rest : (BitVec.setWidth 32 (BitVec.ofNat 64
          (c.output.scriptPubKey.code.val.length + 29)) - 29#32).toNat =
          c.output.scriptPubKey.code.val.length := by
        rw [BitVec.toNat_sub, word _ (by omega)]
        change (2 ^ 32 - 29 + _) % 2 ^ 32 = _
        omega
      rw [rest]
      by_cases fits : c.output.scriptPubKey.code.val.length ≤ 10000
      · rw [ite_eq_left fits]
        exact opened _ (by x_fact) (by x_fact) (by x_fact) (by x_fact) (by x_fact)
          (by simpa [Forward, put] using df) ret fits _
      · rw [ite_eq_right fits]
        x_run code'' 464
        exact left _ (by x_fact) (by simpa [Forward, put] using df) (.inr (by omega)) _

end BtcLean.Impl.ISA.X86.Chain
