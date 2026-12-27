import BtcLean.Impl.ISA.RV64.Parse.TakeWhole
import BtcLean.Impl.ISA.X86.Parse.TakeCalls

/-!
  # The constructor of a transaction in Core on x86-64

  Checked claims:
  * `leads_takeTx`: the constructor takes over the parts of a mutable
    transaction, and the new object represents the transaction with its flag
    and both of its ids.
-/

namespace BtcLean.Impl.ISA.X86.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.Parse (BodyAt RawAt Done shut shut_given shut_tighter Made rawLayout
  txLayout Cleared made_tx body_short Moved)
open BtcLean.Impl.ISA.RV64.Chain (Spells changes_parts changes_frozen changes_copy copy_trans
  Since spells_across)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open Chain Wide

/-- The places of the constructor. The object is at RDI and the source at RSI. -/
structure TakeSite (p : Permissions) (r : Nat → Word) (w : Word) : Prop where
  /-- The return address is canonical. -/
  link : Canonical w
  /-- The stack. -/
  stack : Owned (reads p) (writes p) 16 (r 4 - 4568#64, 4576)
  /-- The object. -/
  object : Owned (reads p) (writes p) 8 (r 7, 128)
  /-- The source. -/
  source : Owned (reads p) (writes p) 8 (r 6, 56)
  /-- The object is not on the stack. -/
  one : Apart (r 4 - 4568#64, 4576) (r 7, 128)
  /-- The source is not on the stack. -/
  two : Apart (r 4 - 4568#64, 4576) (r 6, 56)
  /-- The source is not the object. -/
  three : Apart (r 6, 56) (r 7, 128)

/-- The ranges that the constructor uses. -/
abbrev takenBy (r : Nat → Word) : List (Word × Nat) :=
  [(r 4 - 4568#64, 4568), (r 7, 128), (r 6, 56)]

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {far : Word → Prop}
  {fs v : Word} {m : Memory} {r : Nat → Word} {f : Flags} {tx : Tx}

/-- What holds between two calls of the constructor. -/
structure Taking (p : Permissions) (lib : Library) (fs v : Word) (r : Nat → Word) (m : Memory)
    (u : Nat → Word) (heap : Memory) : Prop where
  /-- The code and the constants. -/
  env : HashEnv p lib fs v heap
  /-- The object. -/
  u3 : u 3 = r 7
  /-- The stack pointer. -/
  u4 : u 4 = r 4 - 40#64
  /-- Registers that the constructor never touches. -/
  kept : Keeps [12, 13, 14, 15] u r
  /-- The direction flag is clear. -/
  df : Forward u
  /-- The saved frame pointer. -/
  s1 : readLE heap (r 4 - 8#64) 8 = r 5
  /-- The saved object register. -/
  s2 : readLE heap (r 4 - 16#64) 8 = r 3
  /-- The copy of the guard. -/
  canary : readLE heap (r 4 - 32#64) 8 = v
  /-- The return address. -/
  ret : readLE heap (r 4) 8 = readLE m (r 4) 8
  /-- The source is empty. -/
  cleared : Cleared (r 6) heap
  /-- The object has the parts of the source. -/
  copied : Copy m heap (r 7) (r 6) 56
  /-- The changes so far. -/
  changes : Changes [(r 4 - 4568#64, 4568), (r 7, 121), (r 6, 56)] m heap

/-- A call that uses the stack below the constructor and stores a result in the object
keeps what holds between the calls. -/
theorem Taking.step {u w : Nat → Word} {heap out : Memory} {qs : List (Word × Nat)}
    (s : Taking p lib fs v r m u heap) (site : TakeSite p r (readLE m (r 4) 8))
    (changes : Changes qs heap out)
    (inside : ∀ q ∈ qs, Part q (r 4 - 4568#64, 4528) ∨ Part q (r 7 + 56#64, 65))
    (keeps : Keeps [3, 4, 12, 13, 14, 15] w u) (df : Forward w) :
    Taking p lib fs v r m w out := by
  have ⟨link, stack, object, source, one, two, three⟩ := site
  have ⟨env, u3, u4, kept, _, s1, s2, canary, ret, cleared, copied, past⟩ := s
  have within : Changes [(r 4 - 4568#64, 4528), (r 7 + 56#64, 65)] heap out := by
    refine changes_parts changes fun q mem => ?_
    rcases inside q mem with part | part
    · exact ⟨_, .head _, part⟩
    · exact ⟨_, .tail _ (.head _), part⟩
  have keep : Frozen (user p) heap out := by
    refine changes_frozen within (List.forall_mem_cons.mpr
      ⟨?_, List.forall_mem_singleton.mpr ?_⟩)
    · have full : Span (writes p) (r 4 - 4568#64) 4576 := stack.write
      exact span_inside (a := r 4 - 4568#64) (n := 4528) full (by region) (by
        have := full.1
        omega)
    · have full : Span (writes p) (r 7) 128 := object.write
      exact span_inside (a := r 7 + 56#64) (n := 65) full (by region) (by
        have := full.1
        bv_omega)
  refine ⟨env.frozen keep, (keeps 3 (by decide)).trans u3, (keeps 4 (by decide)).trans u4,
    fun j mem => (keeps j (by simp_all)).trans (kept j mem), df, by x_fact, by x_fact,
    by x_fact, by x_fact, ?_, ?_, ?_⟩
  · have ⟨c0, c1, c2, c3, c4, c5⟩ := cleared
    exact ⟨by x_fact, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact⟩
  · exact copy_trans (changes_copy within (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨by region, by region⟩)) copied
  · exact past.trans (changes_parts within (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨⟨_, .inl rfl, by region⟩, ⟨_, .inr (.inl rfl), by region⟩⟩))

set_option maxRecDepth 65536 in
/-- The constructor takes over the parts and clears the source. -/
theorem takeStart (env : HashEnv p lib fs v m) (site : TakeSite p r (readLE m (r 4) 8))
    (df : Forward r) :
    Leads p lib ⟨coreAMD64TakeTxBase, r, f, m, fs⟩ fun t =>
      t.pc = coreAMD64HasWitnessBase ∧ t.fsBase = fs ∧
      readLE t.mem (r 4 - 48#64) 8 = coreAMD64TakeTxBase + 114#64 ∧
      t.regs 4 = r 4 - 48#64 ∧ t.regs 7 = r 7 ∧
      Taking p lib fs v r m (put t.regs 4 (r 4 - 40#64)) t.mem := by
  have ⟨link, stack, object, source, one, two, three⟩ := site
  have guard := env.host.guard
  have value := env.known.value
  have slotAway : Apart (r 4 - 4568#64, 4576) (fs + 40#64, 8) :=
    apart_fixed env.known.fixed stack.write Part.refl Part.refl
  have code' := env.code .takeTx
  x_run code'
  refine .done ?_
  dsimp only
  refine ⟨rfl, rfl, by x_fact; rfl, by x_fact, by x_fact, ?_⟩
  refine ⟨env, by x_fact, by x_fact, by x_keeps, by x_fact, by x_fact, by x_fact, by x_fact,
    by x_fact, ?_, ?_, by region⟩
  · exact ⟨by x_fact, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact⟩
  · refine copy_eight (copy_eight (copy_eight (copy_eight (copy_eight (copy_eight (copy_eight
      copy_zero ?_) ?_) ?_) ?_) ?_) ?_) ?_
    all_goals
      try rw [show (BitVec.ofNat 64 0 : Word) = 0#64 from rfl, BitVec.add_zero, BitVec.add_zero]
      x_fact

/-- The end of the constructor. -/
theorem takeEnd {u : Nat → Word} {g : Flags} {heap : Memory}
    (site : TakeSite p r (readLE m (r 4) 8)) (s : Taking p lib fs v r m u heap) :
    Leads p lib ⟨coreAMD64TakeTxBase + 153#64, u, g, heap, fs⟩
      (Returned saved ⟨coreAMD64TakeTxBase, r, f, m, fs⟩ (takenBy r)
        fun _ out => out = heap) := by
  have ⟨link, stack, object, source, one, two, three⟩ := site
  have guard := s.env.host.guard
  have value := s.env.known.value
  have u4 := s.u4
  have canary := s.canary
  have s1 := s.s1
  have s2 := s.s2
  have ret := s.ret
  have kept := s.kept
  have df := s.df
  have back : Canonical (readLE heap (r 4) 8) := ret ▸ link
  have past : Changes (takenBy r) m heap := changes_parts s.changes (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨⟨_, .inl rfl, by region⟩, ⟨_, .inr (.inl rfl), by region⟩,
      ⟨_, .inr (.inr rfl), by region⟩⟩)
  have code' := s.env.code .takeTx
  x_run code'
  x_run code'
  x_return

set_option maxRecDepth 65536 in
/-- The constructor stores the flag for witness data and asks for the first id. -/
theorem takeFlag {u : Nat → Word} {g : Flags} {heap : Memory}
    (site : TakeSite p r (readLE m (r 4) 8)) (s : Taking p lib fs v r m u heap) {flag : Bool}
    (u0 : (u 0).truncate 8 = if flag then 1#8 else 0#8) :
    Leads p lib ⟨coreAMD64TakeTxBase + 114#64, u, g, heap, fs⟩ fun t =>
      t.pc = coreAMD64ComputeTxidBase ∧ t.fsBase = fs ∧
      readLE t.mem (r 4 - 48#64) 8 = coreAMD64TakeTxBase + 129#64 ∧
      t.regs 4 = r 4 - 48#64 ∧ t.regs 7 = r 7 + 57#64 ∧ t.regs 6 = r 7 ∧
      Taking p lib fs v r m (put t.regs 4 (r 4 - 40#64)) t.mem ∧
      readLE t.mem (r 7 + 56#64) 1 = if flag then 1#64 else 0#64 := by
  have ⟨link, stack, object, source, one, two, three⟩ := site
  have u3 := s.u3
  have u4 := s.u4
  have code' := s.env.code .takeTx
  x_run code'
  refine .done ?_
  dsimp only
  have changes : Changes [(r 7 + 56#64, 1), (r 4 - 48#64, 8)] heap (storeLE 8 (storeLE 1 heap
      (r 7 + 56#64) (BitVec.setWidth 64 (BitVec.setWidth 8 (u 0))))
      (r 4 + 18446744073709551568#64) 8542049#64) := by
    region
  refine ⟨rfl, rfl, by x_fact; rfl, by x_fact, by x_fact, by x_fact, ?_, ?_⟩
  · refine s.step site changes (List.forall_mem_cons.mpr
      ⟨.inr (by region), List.forall_mem_singleton.mpr (.inl (by region))⟩) ?_ s.df
    intro j mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp only [↓readPut]
    all_goals first
      | exact u3.symm
      | exact u4.symm
  · have byte : BitVec.setWidth 8 (u 0) = if flag then 1#8 else 0#8 := u0
    x_fact
    rw [byte]
    cases flag <;> rfl

set_option maxRecDepth 65536 in
/-- The constructor of a transaction. It takes over the parts at RSI and makes the
object at RDI. -/
theorem leads_takeTx (env : HashEnv p lib fs v m) (site : TakeSite p r (readLE m (r 4) 8))
    (df : Forward r) (made : Made H rawLayout far (r 6) tx m)
    (mine : ∀ q ∈ takenBy r, H.Owned m q.1 q.2)
    (hidden : ∀ q ∈ takenBy r, ∀ y, Hits q y → far y)
    (short : (Codec.encode tx).length < 2 ^ 32) :
    Leads p lib ⟨coreAMD64TakeTxBase, r, f, m, fs⟩
      (Returned saved ⟨coreAMD64TakeTxBase, r, f, m, fs⟩ (takenBy r)
        fun _ heap => Cleared (r 6) heap ∧ Made H txLayout far (r 7) tx heap) := by
  have ⟨_, parts, fresh, all⟩ := made
  have ⟨link, stack, object, source, one, two, three⟩ := site
  have guard := env.host.guard
  have value := env.known.value
  have slotAway : Apart (r 4 - 4568#64, 4576) (fs + 40#64, 8) :=
    apart_fixed env.known.fixed stack.write Part.refl Part.refl
  have code' := env.code .takeTx
  have keeps {u : Nat → Word} {out : Memory} (s : Taking p lib fs v r m u out) (y : Word)
      (own : parts y) : out y = m y :=
    s.changes y fun q mem => Nat.not_lt.mp fun hit => (fresh y own).2 (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl
      · exact hidden (r 4 - 4568#64, 4568) (.head _) y hit
      · exact hidden (r 7, 128) (.tail _ (.head _)) y
          ((show Part (r 7, 121) (r 7, 128) by region) y hit)
      · exact hidden (r 6, 56) (.tail _ (.tail _ (.head _))) y hit)
  have head : Shown (reads p) 8 (r 7, 56) :=
    ⟨object.aligned, Nat.le_trans (Nat.add_le_add_left (by decide : 56 ≤ 128) _) object.read.1,
      fun i lt => object.read.2 i (Nat.lt_trans lt (by decide : 56 < 128))⟩
  have rawNow {u : Nat → Word} {out : Memory} (s : Taking p lib fs v r m u out) :
      RawAt (shut (user p) (Done parts (r 7) 56)) (r 7) tx out :=
    all (r 7) out head (Moved.copy s.copied) (keeps s)
  have away {q big : Word × Nat} {n : Nat} (mem : big ∈ takenBy r) (part : Part q big)
      (gap : Apart q (r 7, n)) (y : Word) (hit : Hits q y) : ¬Done parts (r 7) n y := by
    rintro (own | own)
    · exact (fresh y own).2 (hidden big mem y (part y hit))
    · exact gap y hit own
  refine (takeStart env site df).bind fun t done => ?_
  obtain ⟨pc, u, g, m1, fs1⟩ := t
  obtain ⟨at_, tls, link1, sp, arg, s⟩ := done
  dsimp only at at_ tls link1 sp arg s
  subst pc fs1
  refine (leads_flagTx (parts := parts) (tx := tx) s.env ?link ?df ?stack ?raw ?gap).bind
    fun t done => ?_
  case link =>
    rw [sp, link1]
    unfold Canonical
    decide
  case df => exact s.df
  case stack =>
    rw [sp]
    region
  case raw =>
    rw [arg]
    exact rawNow s
  case gap =>
    rw [sp, arg]
    exact away (.head _) (by region) (by region)
  obtain ⟨pc, w, g2, m2, fs2⟩ := t
  obtain ⟨at_, top, kept, tls, dir, more, flag⟩ := done
  dsimp only at at_ top kept tls dir more flag
  rw [sp, link1] at at_
  rw [sp] at more
  subst pc
  replace tls : fs2 = fs := tls
  subst fs2
  have s2 : Taking p lib fs v r m w m2 := by
    refine s.step site more (List.forall_mem_singleton.mpr (.inl (by region))) ?_ dir
    intro j mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact kept 3 (by decide)
    · rw [top, sp]
      simp only [↓readPut]
      bv_omega
    all_goals exact kept _ (by decide)
  refine (takeFlag site s2 flag).bind fun t done => ?_
  obtain ⟨pc, a3, g3, m3, fs3⟩ := t
  obtain ⟨at_, tls, link2, sp2, dst, arg2, s3, segwit⟩ := done
  dsimp only at at_ tls link2 sp2 dst arg2 s3 segwit
  subst pc fs3
  have body {u : Nat → Word} {out : Memory} {n : Nat} (s : Taking p lib fs v r m u out)
      (segwit : readLE out (r 7 + 56#64) 1 = if tx.isSegWit then 1#64 else 0#64)
      (low : 57 ≤ n) : BodyAt (shut (user p) (Done parts (r 7) n)) (r 7) tx out := by
    have shown : Shown (reads p) 8 (r 7, 57) :=
      ⟨object.aligned, Nat.le_trans (Nat.add_le_add_left (by decide : 57 ≤ 128) _) object.read.1,
        fun i lt => object.read.2 i (Nat.lt_trans lt (by decide : 57 < 128))⟩
    refine ⟨shut_given shown fun y hit => .inr (Nat.lt_of_lt_of_le hit low), ?_, segwit⟩
    exact (shut_tighter fun y own => own.imp_right fun hit =>
      Nat.lt_of_lt_of_le hit (Nat.le_trans (by decide : 56 ≤ 57) low)).raw (rawNow s)
  refine (leads_txidTx (set := Done parts (r 7) 57) (tx := tx) s3.env ?link ?df ?stack ?body ?dst
    ?gap (body_short short) ?one ?two).bind fun t done => ?_
  case link =>
    rw [sp2, link2]
    unfold Canonical
    decide
  case df => exact s3.df
  case stack =>
    rw [sp2]
    region
  case body =>
    rw [arg2]
    exact body s3 segwit (Nat.le_refl 57)
  case dst =>
    rw [dst]
    region
  case gap =>
    rw [sp2, dst]
    region
  case one =>
    rw [sp2]
    exact away (.head _) (by region) (by region)
  case two =>
    rw [dst]
    exact away (.tail _ (.head _)) (by region) (by region)
  obtain ⟨pc, w2, g4, m4, fs4⟩ := t
  obtain ⟨at_, top, kept, tls, dir, more, txid⟩ := done
  dsimp only at at_ top kept tls dir more txid
  rw [sp2, link2] at at_
  rw [sp2, dst] at more
  rw [dst] at txid
  subst pc
  replace tls : fs4 = fs := tls
  subst fs4
  have s4 : Taking p lib fs v r m w2 m4 := by
    refine s3.step site more (List.forall_mem_cons.mpr
      ⟨.inl (by region), List.forall_mem_singleton.mpr (.inr (by region))⟩) ?_ dir
    intro j mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact kept 3 (by decide)
    · rw [top, sp2]
      simp only [↓readPut]
      bv_omega
    all_goals exact kept _ (by decide)
  have segwit4 : readLE m4 (r 7 + 56#64) 1 = if tx.isSegWit then 1#64 else 0#64 := by
    rw [← segwit]
    exact read_copied (changes_copy more (by simpa using ⟨by region, by region⟩))
  have done {u : Nat → Word} {out : Memory} (s : Taking p lib fs v r m u out)
      (segwit : readLE out (r 7 + 56#64) 1 = if tx.isSegWit then 1#64 else 0#64)
      (txid : Spells (r 7 + 57#64) tx.txid.bytes out)
      (wtxid : Spells (r 7 + 89#64) tx.wtxid.bytes out) :
      Cleared (r 6) out ∧ Made H txLayout far (r 7) tx out := by
    have past : Changes (takenBy r) m out := changes_parts s.changes (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨⟨_, .inl rfl, by region⟩, ⟨_, .inr (.inl rfl), by region⟩,
        ⟨_, .inr (.inr rfl), by region⟩⟩)
    refine ⟨s.cleared, made_tx made s.copied (fun y own free => ?_) segwit txid wtxid⟩
    exact (Since.changes past mine).keeps y own fun q mem =>
      Nat.not_lt.mp fun hit => free (hidden q (by simpa using mem) y hit)
  have finish {u : Nat → Word} {g : Flags} {heap : Memory} (s : Taking p lib fs v r m u heap)
      (claim : Cleared (r 6) heap ∧ Made H txLayout far (r 7) tx heap) :
      Leads p lib ⟨coreAMD64TakeTxBase + 153#64, u, g, heap, fs⟩
        (Returned saved ⟨coreAMD64TakeTxBase, r, f, m, fs⟩ (takenBy r)
          fun _ out => Cleared (r 6) out ∧ Made H txLayout far (r 7) tx out) :=
    (takeEnd site s).mono fun t back => { back with out := back.out ▸ claim }
  have u3 := s4.u3
  have u4 := s4.u4
  have guard := s4.env.host.guard
  have value := s4.env.known.value
  have flagRead : Span (reads p) (a3 3 + 56#64) 1 := by
    rw [show a3 3 = r 7 from s3.u3]
    have flagShown : Shown (reads p) 1 (r 7 + 56#64, 1) := by region
    exact flagShown.read
  have code' := s4.env.code .takeTx
  x_run code'
  rw [show a3 3 = r 7 from s3.u3, segwit4]
  have w3 : a3 3 = r 7 := s3.u3
  refine leads_branch (fun zero => ?_) fun one => ?_
  · have plain : tx.isSegWit = false := by
      cases h : tx.isSegWit
      · rfl
      · rw [h] at zero
        exact absurd zero (by decide)
    x_run code' 153
    have spell : Spells (r 7 + 57#64) tx.txid.bytes m4 := txid.2
    have size : tx.txid.bytes.length = 32 := tx.txid.length_val
    have same : tx.wtxid.bytes = tx.txid.bytes := by
      cases h : tx with
      | legacy => rfl
      | empty => rfl
      | segwit =>
        rw [h] at plain
        exact Bool.noConfusion plain
    apply fun s claim => finish (u := _) (g := _) (heap := _) s claim
    case s =>
      refine s4.step site (qs := [(r 7 + 89#64, 32)]) (by region)
        (List.forall_mem_singleton.mpr (.inr (by region))) (fun j mem => ?_) s4.df
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals simp only [↓readPut]
      all_goals first
        | exact s4.u3.symm
        | exact top.symm
        | exact (kept _ (by decide)).symm
    case claim =>
      refine done (u := w2) (s4.step site (qs := [(r 7 + 89#64, 32)]) ?changes
        (List.forall_mem_singleton.mpr (.inr (by region))) (fun _ _ => rfl) s4.df) ?seg ?first
        ?second
      case changes => region
      case seg => x_fact
      case first =>
        exact spells_across spell (rs := [(r 7 + 89#64, 32)]) (by region) size (by region)
      case second =>
        rw [same]
        have copy : Copy m4 (storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 m4 (r 7 + 89#64)
            (readLE m4 (r 7 + 57#64) 8)) (r 7 + 97#64) (readLE m4 (r 7 + 65#64) 8))
            (r 7 + 105#64) (readLE m4 (r 7 + 73#64) 8)) (r 7 + 113#64)
            (readLE m4 (r 7 + 81#64) 8)) (r 7 + 89#64) (r 7 + 57#64) 32 := by
          refine copy_eight (copy_eight (copy_eight (copy_eight copy_zero ?_) ?_) ?_) ?_
          all_goals
            try rw [show (BitVec.ofNat 64 0 : Word) = 0#64 from rfl, BitVec.add_zero,
              BitVec.add_zero]
            x_fact
        intro i lt
        exact (copy i (by omega)).trans (spell i lt)
  · have witnessed : tx.isSegWit = true := by
      cases h : tx.isSegWit
      · rw [h] at one
        exact absurd rfl one
      · rfl
    x_run code'
    have push : Changes [(r 4 - 48#64, 8)] m4
        (storeLE 8 m4 (r 4 + 18446744073709551568#64) 8542108#64) := by
      region
    have s5 : Taking p lib fs v r m w2
        (storeLE 8 m4 (r 4 + 18446744073709551568#64) 8542108#64) :=
      s4.step site push (List.forall_mem_singleton.mpr (.inl (by region))) (fun _ _ => rfl) s4.df
    have segwit5 : readLE (storeLE 8 m4 (r 4 + 18446744073709551568#64) 8542108#64)
        (r 7 + 56#64) 1 = if tx.isSegWit then 1#64 else 0#64 := by
      x_fact
    have txid5 : Spells (r 7 + 57#64) tx.txid.bytes
        (storeLE 8 m4 (r 4 + 18446744073709551568#64) 8542108#64) :=
      spells_across txid.2 push tx.txid.length_val (by region)
    have ret : readLE (storeLE 8 m4 (r 4 + 18446744073709551568#64) 8542108#64)
        (r 4 + 18446744073709551568#64) 8 = 8542108#64 := by
      x_fact
    refine (leads_wtxidTx (set := Done parts (r 7) 89) (tx := tx) s5.env ?link ?df ?stack ?body
      ?dst ?gap short ?one ?two).bind fun t done => ?_
    case link =>
      simp only [↓readPut]
      rw [ret]
      unfold Canonical
      decide
    case df => exact s4.df
    case stack =>
      simp only [↓readPut]
      region
    case body =>
      simp only [↓readPut]
      exact body s5 segwit5 (by decide)
    case dst =>
      simp only [↓readPut]
      region
    case gap =>
      simp only [↓readPut]
      region
    case one =>
      simp only [↓readPut]
      exact away (.head _) (by region) (by region)
    case two =>
      simp only [↓readPut]
      exact away (.tail _ (.head _)) (by region) (by region)
    obtain ⟨pc, w3, g5, m5, fs5⟩ := t
    obtain ⟨at_, top5, kept5, tls, dir5, more5, wtxid⟩ := done
    dsimp only at at_ top5 kept5 tls dir5 more5 wtxid
    simp only [↓readPut] at at_ top5 more5 wtxid
    rw [ret] at at_
    subst pc
    replace tls : fs5 = fs := tls
    subst fs5
    have s6 : Taking p lib fs v r m w3 m5 := by
      refine s5.step site more5 (List.forall_mem_cons.mpr
        ⟨.inl (by region), List.forall_mem_singleton.mpr (.inr (by region))⟩) (fun j mem => ?_) dir5
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
      · exact kept5 3 (by decide)
      · rw [top5, s4.u4]
        bv_omega
      all_goals exact kept5 _ (by decide)
    have segwit6 : readLE m5 (r 7 + 56#64) 1 = if tx.isSegWit then 1#64 else 0#64 := by
      rw [← segwit5]
      exact read_copied (changes_copy more5 (by simpa using ⟨by region, by region⟩))
    have txid6 : Spells (r 7 + 57#64) tx.txid.bytes m5 :=
      spells_across txid5 more5 tx.txid.length_val (by region)
    have u3 := s6.u3
    have code' := s6.env.code .takeTx
    x_run code' 153
    exact finish s6 (done s6 segwit6 txid6 wtxid.2)

end BtcLean.Impl.ISA.X86.Parse
