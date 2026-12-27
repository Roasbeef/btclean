import BtcLean.Impl.ISA.RV64.AtomicByte
import BtcLean.Impl.ISA.RV64.Chain.Scripts.ScriptKey
import BtcLean.Impl.ISA.RV64.Chain.Scripts.ScriptTable

/-!
# A transaction that the script cache holds

The lookup has found the key. The function marks the entry unless its caller stores the results of
whole transactions, and it returns true.

Checked claims:

* `leads_scriptHit`: the function goes to the return with the result true.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Script (Flags)
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {V : CoinView p H}
  {K : ScriptCaches p H} {r : Nat → Word} {cell table marks : Word} {flags : Flags} {tx : Tx}
  {utxos : UtxoSet} {coins : List Coin} {F : List (Word × Nat)} {m : Memory}
  {entries : List (List UInt8)}

/-- The code that goes to the atomic OR of a byte. -/
def markImage (_ : Unit) : CodeImage := ⟨CacheTableCode.fetchOr.base, CacheTableCode.fetchOr.code⟩

/-- A call of the atomic OR of a byte changes that byte. -/
theorem leads_mark {r : Nat → Word} (cover : lib.Covers (AtomicByte.library p))
    (stub : Linked p markImage m) (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 4096#64, 4096))
    (read : Span p.readable (r 10) 1) (write : Span p.writable (r 10) 1)
    (apart : Apart (r 2 - 4096#64, 4096) (r 10, 1)) :
    Leads p lib ⟨CacheTableCode.fetchOr.base, r, m⟩ (Returned ⟨CacheTableCode.fetchOr.base, r, m⟩
      [(r 2 - 4096#64, 4096), (r 10, 1)] fun _ _ => True) := by
  have scratch : (r 2 - 4096).toNat = (r 2 - 4096#64).toNat := rfl
  obtain ⟨ready, live, allowed⟩ := cover ⟨CacheTableCode.fetchOr.base, r, m⟩
    { entry := ⟨CacheTableCode.fetchOr, by simp, rfl, (stub ()).1, (stub ()).2⟩
      aligned := by
        have := stack.aligned
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at this ⊢
        omega
      link := link
      scratch := ⟨stack.read, stack.write⟩
      target := ⟨read, write, apart.reads⟩ }
  refine .call ready live fun t reply => .done ?_
  obtain ⟨back, changes⟩ := allowed t reply
  exact ⟨back, changes, trivial⟩

private theorem byte_index {i : Nat} (small : i < 2 ^ 32) :
    BitVec.signExtend 64 (BitVec.ofNat 32 i >>> 3) = BitVec.ofNat 64 (i / 8) := by
  have wide : BitVec.signExtend 64 (BitVec.ofNat 32 i >>> 3) =
      BitVec.setWidth 64 (BitVec.ofNat 32 i >>> 3) := by
    generalize BitVec.ofNat 32 i = x
    bv_decide
  rw [wide]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt small, Nat.shiftRight_eq_div_pow]

set_option maxRecDepth 65536 in
/-- The function returns true for a key in the cache. It may set the bit of its entry. -/
theorem leads_scriptHit (site : ScriptSite (lib := lib) V K r flags tx utxos coins F m)
    (cover : lib.Covers (AtomicByte.library p)) (stub : Linked p markImage m)
    (cache : ScriptTable p r K.place table marks entries m) {u : Nat → Word} {mid : Memory}
    {i : Nat} (inside : i < entries.length) (slot : (u 24).setWidth 32 = BitVec.ofNat 32 i)
    (regs : ScriptRegs r u)
    (changes : Changes [(r 2 - 4848#64, 4848)] m mid)
    (saved : ScriptSaved p lib cell r flags mid) :
    Leads p lib ⟨coreRV64CheckInputScriptsBase + 1732#64, u, mid⟩ fun out =>
      out.pc = coreRV64CheckInputScriptsBase + 1444#64 ∧ out.regs 2 = r 2 - 752#64 ∧
        out.regs 8 = 1#64 ∧ Keeps [3, 4] out.regs r ∧
          Changes [(r 2 - 4848#64, 4848), (marks, (entries.length + 7) / 8)] m out.mem ∧
            ScriptSaved p lib cell r flags out.mem := by
  have stack := site.stack
  have code := saved.code .checkInputScripts
  have keep := saved.host.keep
  obtain ⟨u2, u9, u18, u19, u22, u23, kept⟩ := id regs
  have full := saved.full
  have vc : readLE mid (r 2 - 736#64) 8 = K.place := by rw [saved.place, site.place]
  have object := cache.object
  rv_run code
  by_cases store : r 15 = 0#64
  · rw [ite_eq_left store]
    rv_run code
    have small : i < 2 ^ 32 := Nat.lt_trans inside cache.small
    have index : BitVec.signExtend 64 (BitVec.setWidth 32 (u 24) >>> 3) =
        BitVec.ofNat 64 (i / 8) := by rw [slot, byte_index small]
    have flagged : readLE mid (K.place + 136#64) 8 = marks :=
      (read_copied (changes_copy changes (List.forall_mem_singleton.mpr (by
        have := cache.apart
        region)))).trans cache.flagged
    have early : Frozen p m mid := changes_frozen (p := p) changes
      (List.forall_mem_singleton.mpr (span_at (x := r 2) (At.sub rfl) (At.sub rfl) rfl stack.write))
    have part : Part (marks + BitVec.ofNat 64 (i / 8), 1) (marks, (entries.length + 7) / 8) :=
      fun x hit => by
        obtain ⟨j, lt, rfl⟩ := Hits.offset hit
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact hits_offset (by omega)
    have read : Span p.readable (marks + BitVec.ofNat 64 (i / 8)) 1 :=
      cache.bits.field (i / 8) 1 (by omega)
    have write : Span p.writable (marks + BitVec.ofNat 64 (i / 8)) 1 :=
      cache.marked.field (i / 8) 1 (by omega)
    have gap : Apart (r 2 - 752#64 - 4096#64, 4096) (marks + BitVec.ofNat 64 (i / 8), 1) :=
      apart_parts cache.off (by region) part
    have gapSlots : Apart (scriptStack r) (marks + BitVec.ofNat 64 (i / 8), 1) :=
      apart_parts cache.off (fun _ h => h) part
    rv_call leads_mark cover (stub.frozen early) (link := by rv_side) (stack := by rv_side)
      (read := by simp only [↓readPut, flagged, index]; exact read)
      (write := by simp only [↓readPut, flagged, index]; exact write)
      (apart := by simp only [↓readPut, flagged, index]; exact gap)
      with q heap written -
    rv_run code 1444
    have address : readLE mid (K.place + 136#64) 8 +
        BitVec.signExtend 64 (BitVec.setWidth 32 (u 24) >>> 3) =
          marks + BitVec.ofNat 64 (i / 8) := by rw [flagged, index]
    rw [address] at written
    have later : Changes [(r 2 - 4848#64, 4848), (marks, (entries.length + 7) / 8)] mid heap :=
      written.parts fun q mem => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
        rcases mem with rfl | rfl
        · exact ⟨_, List.mem_cons_self, by region⟩
        · exact ⟨(marks, (entries.length + 7) / 8), by simp, part⟩
    have own : ∀ q ∈ [(r 2 - 752#64 - 4096#64, 4096), (marks + BitVec.ofNat 64 (i / 8), 1)],
        Span p.writable q.1 q.2 := by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      refine ⟨?_, write⟩
      rw [BitVec.sub_sub]
      exact span_at (x := r 2) (At.sub rfl) (At.sub rfl) rfl stack.write
    have grown : Changes [(r 2 - 4848#64, 4848), (marks, (entries.length + 7) / 8)] m heap := by
      region
    have saved' : ScriptSaved p lib cell r flags heap := by
      refine saved.copied (changes_frozen written own) (changes_copy written ?_)
        (changes_copy written ?_) (changes_copy written ?_) (changes_copy written ?_)
        (changes_copy written ?_) <;>
        simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
          and_true] <;>
        exact ⟨by region, by region⟩
    refine .done ⟨rfl, ?_, ?_, ?_, grown, saved'⟩ <;> dsimp only
    · rv_fact
    · rv_fact
    · rv_keeps
  · rw [ite_eq_right store]
    rv_run code 1444
    have grown : Changes [(r 2 - 4848#64, 4848), (marks, (entries.length + 7) / 8)] m mid := by
      region
    refine .done ⟨rfl, ?_, ?_, ?_, grown, saved⟩ <;> dsimp only
    · rv_fact
    · rv_fact
    · rv_keeps

end BtcLean.Impl.ISA.RV64.Chain
