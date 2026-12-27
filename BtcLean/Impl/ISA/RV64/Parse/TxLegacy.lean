import BtcLean.Impl.ISA.RV64.Parse.TxDraft
import BtcLean.Impl.ISA.RV64.Parse.TxFail

/-!
  # Legacy transactions in Core's transaction reader on RV64

  Checked claims:
  * `txLegacy`: if the first vector has inputs, the outputs come next.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE put)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open CoreSpend (Data)
open Chain Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {cell kind v a b d o : Word}
  {size c n most all : Nat} {ver : UInt32} {tail rest : List UInt8} {ins : CountedList TxIn}
  {m heap out : Memory} {r u : Nat → Word}

/-- The end of a vector with records is not its start. -/
theorem OpenVector.full {xs : List TxIn} {h : Word}
    (s : OpenVector H inputLayout m h d xs heap) (some : xs ≠ []) :
    d ≠ d + BitVec.ofNat 64 (104 * xs.length) := by
  have pos := List.length_pos_iff.mpr some
  have low : d.toNat + 104 * xs.length < 2 ^ 63 := s.block.low
  have := offsets_ne (b := d) (o := 0) (q := 104 * xs.length) (by omega) (by omega)
  rwa [BitVec.add_zero] at this

/-- A store to the lower locals of the function. -/
theorem TxMid.local (s : TxMid p lib H cell kind v r m a b size o ver c rest heap)
    (site : TxSite p r a b size) (owns : ReaderOwns H r a b (r 11) size 4992 16 m)
    (stores : Changes [(r 2 - 368#64, 32), (r 2 - 312#64, 128)] heap out)
    (env : ParseHost p lib H cell kind v out) :
    TxMid p lib H cell kind v r m a b size o ver c rest out ∧
      Since H [] [(r 2 - 368#64, 32), (r 2 - 312#64, 128)] 0 heap out := by
  have ⟨link, stack, _, one, two, three, four, _, _, _, eight⟩ := site
  have low := s.since.owned owns.stack
  have step := Since.changes (H := H) stores
    (by simpa using ⟨taken_part low (by region), taken_part low (by region)⟩)
  exact ⟨s.next site owns step env
    (s.feed.since step (by simpa using ⟨by region, by region⟩)
      (by simpa using ⟨by region, by region⟩))
    (by simpa [Covered] using ⟨.inr (by region), .inr (by region)⟩)
    (by simpa using ⟨by region, by region⟩) (by simpa using ⟨by region, by region⟩), step⟩

/-- The vector of inputs survives such a store. -/
theorem OpenVector.local {xs : List TxIn}
    (s : OpenVector H inputLayout m (r 2 - 176#64) d xs heap)
    (owns : ReaderOwns H r a b (r 11) size 4992 16 m)
    (step : Since H [] [(r 2 - 368#64, 32), (r 2 - 312#64, 128)] 0 heap out)
    (stores : Changes [(r 2 - 368#64, 32), (r 2 - 312#64, 128)] heap out) :
    OpenVector H inputLayout m (r 2 - 176#64) d xs out := by
  refine s.since step (changes_copy stores (by simpa using ⟨by region, by region⟩)) ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨fun y hit => (taken_part owns.stack (b := r 2 - 368#64) (k := 32) (by region)).hit
      (r := (r 2 - 368#64, 32)) hit,
    fun y hit => (taken_part owns.stack (b := r 2 - 312#64) (k := 128) (by region)).hit
      (r := (r 2 - 312#64, 128)) hit⟩

set_option maxRecDepth 65536 in
/-- The outputs of a legacy transaction. -/
theorem txLegacy (site : TxSite p r a b size) (owns : ReaderOwns H r a b (r 11) size 4992 16 m)
    (whole : Room H m all) (enough : most + 100 + scriptRoom ≤ all)
    (s : TxMid p lib H cell kind v r m a b size o ver c rest heap)
    (paid : c + 3 * rest.length ≤ most) (opened : OpenVector H inputLayout m (r 2 - 176#64) d
      ins.val heap) (full : ins.val ≠ []) (found : Codec.decode tail = some (ins, rest))
    (less : rest.length ≤ tail.length)
    (z1 : readLE heap (r 2 - 152#64) 8 = 0#64) (z2 : readLE heap (r 2 - 144#64) 8 = 0#64)
    (z3 : readLE heap (r 2 - 136#64) 8 = 0#64) (u2 : u 2 = r 2 - 368#64) (u8 : u 8 = 1#64)
    (u22 : u 22 = r 10) (kept : Keeps [3, 4] u r) :
    Leads p lib ⟨coreRV64ReadTxBase + 302#64, u, heap⟩
      (TxDrafted p lib H cell kind v r m a b size o ver most tail) := by
  have ⟨link, stack, _, one, two, three, four, _, _, _, eight⟩ := site
  have env := s.env
  have ⟨host, fail, heaps, code, known, _, _, _, _⟩ := env
  have ends := opened.full full
  have first := opened.first
  have last : readLE heap (r 2 - 168#64) 8 = d + BitVec.ofNat 64 (104 * ins.val.length) := by
    have last : readLE heap (r 2 - 176#64 + 8#64) 8 = d + BitVec.ofNat 64 (104 * ins.val.length) :=
      opened.last
    rv_fact
  have code' := code .readTx
  rv_run code'
  refine leads_branch (fun same => absurd same.symm ends) fun _ => ?_
  rv_run code'
  refine leads_held (known := fun w out => (w 1 = coreRV64ReadTxBase + 322#64 ∧
    w 2 = r 2 - 368#64 ∧ w 8 = 1#64 ∧ w 10 = r 10 ∧ w 11 = r 2 - 152#64 ∧ w 22 = r 10 ∧
    Keeps [3, 4] w r) ∧ Changes [(r 2 - 368#64, 32), (r 2 - 312#64, 128)] heap out ∧
    ParseHost p lib H cell kind v out)
    ⟨⟨rfl, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩, by region,
      env⟩ fun w m1 ⟨⟨w1, w2, w8, w10, w11, w22, kept⟩, stores, env⟩ => ?_
  have ⟨s, step⟩ := s.local site owns stores env
  refine (txOutputs site owns s (opened.local owns step stores) (by rv_fact) (by rv_fact)
    (by rv_fact) (by rw [w1]; decide) w2 w8 w10 w11 w22 kept
    (whole.after s.since (by omega))).bind fun t done => .done ?_
  rcases done with ⟨ys, rest', next, took, at_, t2, t22, t8, kept, s, opened, made, same⟩ |
    ⟨none, thrown⟩
  · refine .inl ⟨_, rest', _, ys.val, fun time => .legacy ⟨ver, ins, ys, time⟩ full, at_.trans w1,
      s, made_bares opened, made.away fun _ own => .inl own, ?_, fun time => fits_legacy full,
      by unfold cost; omega, by omega, t2, t22, kept⟩
    rw [rest_legacy found full, next]
    rfl
  · refine .inr ⟨?_, thrown⟩
    rw [rest_legacy found full, none]
    rfl

end BtcLean.Impl.ISA.RV64.Parse
