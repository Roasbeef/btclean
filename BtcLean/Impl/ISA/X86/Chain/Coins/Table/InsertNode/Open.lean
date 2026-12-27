import BtcLean.Impl.ISA.RV64.WideFixed
import BtcLean.Impl.ISA.X86.Chain.Coins.Table.InsertNode.Frame
import BtcLean.Impl.ISA.X86.Chain.Coins.Table.InsertNode.Site
import BtcLean.Impl.ISA.X86.Chain.Reached

/-!
# The start of the function that adds an entry to a coin cache on x86-64

Checked claims:

* `insertOpen`: the function has the answer of the growth policy.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (CacheShape Entry changes_copy changes_frozen copy_slice
  fixed_copy outPointHash taken_part)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {v fs : Word} {s : CacheShape}
  {e : Entry} {r : Nat → Word} {m : Memory} {g : Flags}

/-- The answer of the growth policy. -/
def GrowthAnswer (s : CacheShape) (u : Nat → Word) : Prop :=
  (u 0).setWidth 8 = 0#8 ∨ (u 0).setWidth 8 ≠ 0#8 ∧ ∃ n, 2 ≤ n ∧ n ≤ 4 * s.entries.length + 32 ∧
    u 2 = BitVec.ofNat 64 n ∧ 2 * s.count ≤ n

/-- What the entry of the function has stored: five registers of the caller and the guard. -/
private structure InsertPushed (fs : Word) (r : Nat → Word) (mid : Memory) : Prop where
  s14 : readLE mid (r 4 - 8#64) 8 = r 14
  s13 : readLE mid (r 4 - 16#64) 8 = r 13
  s12 : readLE mid (r 4 - 24#64) 8 = r 12
  s5 : readLE mid (r 4 - 32#64) 8 = r 5
  s3 : readLE mid (r 4 - 40#64) 8 = r 3
  sg : readLE mid (r 4 - 48#64) 8 = readLE mid (fs + 40#64) 8

set_option maxRecDepth 65536 in
/-- The function has saved its registers and asked the growth policy. -/
theorem insertOpen (site : InsertNodeSite p lib H v s e fs r m) :
    Leads p lib ⟨coreAMD64InsertNodeBase, r, g, m, fs⟩
      (Reached (coreAMD64InsertNodeBase + 70#64) fs fun u heap =>
        InsertFrame p lib H fs v e r u m heap ∧
          Changes [(r 4 - 4352#64, 4352), (v + 432#64, 8)] m heap ∧ GrowthAnswer s u ∧
          u 5 = BitVec.ofNat 64 (s.bucketOf e.key) ∧ u 13 = outPointHash s.k0 s.k1 e.key) := by
  obtain ⟨setting, link, df, stack, top, taken, cache, off, -, -, -, -, -, table, bucket, code,
    node, one, less, -⟩ := site
  have object : Owned (reads p) (writes p) 8 (v, 456) := cache.object
  have objectOff := off _ (.head _)
  have count := cache.count
  have size := cache.size
  have factor := cache.factor
  have few := cache.few
  have growth := setting.growth
  have small : s.entries.length < 8388600 := less
  have start := fun _ : Unit => setting
  have keep := setting.host.keep
  have guard := setting.host.guard
  have guardFixed := setting.host.guardFixed
  have code' := setting.code .insertNode
  x_run code'
  refine leads_pause (known := fun mid => Changes [(r 4 - 64#64, 64)] m mid ∧
    InsertPushed fs r mid ∧ readLE mid (v + 424#64) 4 = 1065353216#64 ∧
    readLE mid (r 4 + 18446744073709551552#64) 8 = 6957558#64)
    ⟨by region, by constructor <;> x_fact, Eq.trans (b := readLE m (v + 424#64) 4)
      (by x_fact) factor, by x_fact⟩ ?_
  rintro mid ⟨push, saved, factor', ret⟩
  have low : Part (r 4 - 64#64, 64) (r 4 - 4360#64, 4368) := by region
  have pushed : Frozen (user p) m mid := changes_frozen (p := user p) push
    (by simpa using by region)
  have setting0 := (start ()).frozen pushed
  have code0 := setting0.code .insertNode
  have gap : Apart (r 4 + 18446744073709551552#64 - 4096#64, 4104) (v + 424#64, 16) :=
    (objectOff.mono (show Part (r 4 + 18446744073709551552#64 - 4096#64, 4104)
      (r 4 - 4360#64, 4368) by region)).mono_right
      (show Part (v + 424#64, 16) (v, 456) by region)
  have own : Owned (reads p) (writes p) 8 (v + 424#64, 16) := by region
  have frame : Owned (reads p) (writes p) 16 (r 4 + 18446744073709551552#64 - 4104#64, 4104) := by
    region
  have slotTop : Shown (reads p) 8 (r 4 + 18446744073709551552#64, 8) := by region
  have canon : Canonical (readLE mid (r 4 + 18446744073709551552#64) 8) := by
    rw [ret]; simp only [canonical_literal, Nat.reducePow, Nat.reduceLT]
  refine leads_after (by
    apply leads_growthDouble (n := s.count) (k := s.entries.length) growth
    case link => simp only [↓readPut]; exact canon
    case df => simp only [↓readPut, Forward]; exact df
    case stack => simp only [↓readPut]; exact frame
    case top => simp only [↓readPut]; exact slotTop
    case own => simp only [↓readPut]; exact own
    case gap => simp only [↓readPut]; exact gap
    case factor => simp only [↓readPut]; exact factor'
    case count => simp only [↓readPut]
    case few => exact few
    case size => simp only [↓readPut]
    case small => omega
    case one => simp only [↓readPut]) (by assumption) ?_
  intro q flags heap top1 kept forward changes answer frozen
  simp only [↓readPut, addLiterals, subLiteral, BitVec.add_assoc] at top1 changes kept ⊢
  rw [ret]
  have under : Part (r 4 - 4160#64, 4096) (r 4 - 4360#64, 4296) := by region
  rw [show r 4 + 18446744073709547456#64 = r 4 - 4160#64 by bv_omega] at changes
  have q4 : q 4 = r 4 - 56#64 := by rw [top1]; bv_omega
  have apart : Apart (r 4 - 48#64, 56) (v + 432#64, 8) :=
    (objectOff.mono (show Part (r 4 - 48#64, 56) (r 4 - 4360#64, 4368) by region)).mono_right
      (show Part (v + 432#64, 8) (v, 456) by region)
  have copy : Copy mid heap (r 4 - 48#64) (r 4 - 48#64) 56 :=
    changes_copy changes (List.forall_mem_cons.mpr ⟨apart.symm,
      List.forall_mem_singleton.mpr (by region)⟩)
  have still : Frozen (user p) mid heap := changes_frozen (p := user p) changes
    (List.forall_mem_cons.mpr ⟨show RV64.Span (writes p) (v + 432#64) 8 by region,
      List.forall_mem_singleton.mpr (show RV64.Span (writes p) (r 4 - 4160#64) 4096 by region)⟩)
  have total : Changes [(r 4 - 4352#64, 4352), (v + 432#64, 8)] m heap :=
    (push.parts (List.forall_mem_singleton.mpr ⟨_, .head _, by region⟩)).trans
      (changes.parts (List.forall_mem_cons.mpr ⟨⟨_, .tail _ (.head _), .refl⟩,
        List.forall_mem_singleton.mpr ⟨_, .head _, by region⟩⟩))
  have guard' := fixed_copy (p := user p) still guardFixed
  have slot (k : Nat) (a : Word) (eq : r 4 - 48#64 + BitVec.ofNat 64 k = a) (fit : k + 8 ≤ 56) :
      readLE heap a 8 = readLE mid a 8 :=
    eq ▸ read_copied (copy_slice copy (o := k) (k := 8) fit)
  have back : readLE heap (r 4) 8 = readLE m (r 4) 8 :=
    (slot 48 _ (by bv_omega) (by omega)).trans (read_copied (changes_copy push
      (List.forall_mem_singleton.mpr (by region))))
  refine reached ⟨⟨setting0.frozen still,
    (kept 3 (by decide)).trans (by simp only [↓readPut]), q4,
    (kept 12 (by decide)).trans (by simp only [↓readPut]),
    (kept 15 (by decide)).trans (by simp only [↓readPut]), forward, back,
    (slot 40 _ (by bv_omega) (by omega)).trans saved.s14,
    (slot 32 _ (by bv_omega) (by omega)).trans saved.s13,
    (slot 24 _ (by bv_omega) (by omega)).trans saved.s12,
    (slot 16 _ (by bv_omega) (by omega)).trans saved.s5,
    (slot 8 _ (by bv_omega) (by omega)).trans saved.s3,
    ((slot 0 _ (by simp) (by omega)).trans saved.sg).trans (read_copied guard').symm⟩,
    ?total, answer, (kept 5 (by decide)).trans (by simp only [↓readPut]),
    (kept 13 (by decide)).trans (by simp only [↓readPut])⟩
  case total =>
    rw [show r 4 + 18446744073709547264#64 = r 4 - 4352#64 by bv_omega]
    exact total

end BtcLean.Impl.ISA.X86.Chain
