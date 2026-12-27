import BtcLean.Impl.ISA.X86.Parse.HashTx
import BtcLean.Impl.ISA.X86.Chain.Hasher
import BtcLean.Transaction.Txid

/-!
  # The ids of a transaction in Core on x86-64

  Checked claims:
  * `leads_computeTxid`: `CTransaction::ComputeHash` stores the double SHA-256
    of the encoding without the witness data.
  * `leads_computeWtxidRest`: the part of `CTransaction::ComputeWitnessHash` for a
    transaction with witness data stores the double SHA-256 of its whole encoding.
-/

namespace BtcLean.Impl.ISA.X86.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.RV64.Chain (Spells buffered_across changes_frozen changes_parts
  spells_across)
open BtcLean.Impl.ISA.RV64.Parse (BodyAt)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open Core.Sha (Buffered)
open Chain Wide

variable {p : Permissions} {lib : Library} {fs v : Word} {m : Memory} {r : Nat → Word}
  {f : Flags} {tx : Tx}

/-- The places of a call of the hasher. -/
local macro "site" : tactic => `(tactic| (constructor <;> x_side))

/-- A change apart from the hasher. -/
local macro "away" : tactic => `(tactic| (simp only [↓readPut]; region))

/-- A copy with eight more bytes. -/
private theorem copy_eight {m heap : Memory} {a b : Word} {n : Nat} (copy : Copy m heap a b n)
    (same : readLE heap (a + BitVec.ofNat 64 n) 8 = readLE m (b + BitVec.ofNat 64 n) 8) :
    Copy m heap a b (n + 8) := fun i lt => by
  by_cases less : i < n
  · exact copy i less
  · have one := readLE_byte heap (a + BitVec.ofNat 64 n) (w := 8) (i := i - n) (by decide)
      (by omega)
    have two := readLE_byte m (b + BitVec.ofNat 64 n) (w := 8) (i := i - n) (by decide) (by omega)
    rw [same, two, Tokenizer.word, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add,
      Nat.add_sub_cancel' (Nat.not_lt.mp less)] at one
    exact one.symm

set_option maxRecDepth 65536 in
/-- `CTransaction::ComputeHash` stores the id of the transaction RSI at RDI. -/
theorem leads_computeTxid (env : HashEnv p lib fs v m) (code : Linked p CoreParseAMD64.image m)
    (link : Canonical (readLE m (r 4) 8)) (df : Forward r)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 4520#64, 4528))
    (dst : Owned (reads p) (writes p) 1 (r 7, 32)) (gap : Apart (r 4 - 4520#64, 4528) (r 7, 32))
    (body : BodyAt (user p) (r 6) tx m) (short : (Codec.encode tx.body).length < 2 ^ 32) :
    Leads p lib ⟨coreAMD64ComputeTxidBase, r, f, m, fs⟩
      (Returned saved ⟨coreAMD64ComputeTxidBase, r, f, m, fs⟩
        [(r 4 - 4520#64, 4520), (r 7, 32)]
        fun q heap => q 0 = r 7 ∧ Spells (r 7) tx.txid.bytes heap) := by
  have ⟨host, known, hash, _⟩ := env
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have ⟨shown, fixed⟩ := body.object
  have object : Shown (reads p) 8 (r 6, 57) := shown
  have apart : Apart (r 4 - 4520#64, 4528) (r 6, 57) :=
    apart_fixed fixed stack.write Part.refl Part.refl
  have code' := code .computeTxid
  x_run code'
  x_clear heap changes zeros
  have code' := code .computeTxid
  x_run code'
  x_call leads_hasher hash.cover hash.hasher (site := by site) with q heap changes prior
  have slot : readLE heap (r 4 + -32#64) 8 = v := by
    rw [← known.value]
    x_fact
  have code' := code .computeTxid
  x_run code'
  have lane : (Lanes.apply (13136367, 0) (r 4 + -136, 0) Lanes.lowQ).2 = r 4 + -136#64 := rfl
  have silent {M N : Memory} (changes : Changes [(r 4 - 4520#64, 4520)] M N) :
      Frozen (user p) M N := by
    refine changes_frozen changes fun a mem => ?_
    simp only [List.mem_singleton] at mem
    subst mem
    have full : RV64.Span (writes p) (r 4 - 4520#64) 4528 := stack.write
    exact span_inside (a := r 4 - 4520#64) (n := 4520) full (by region) (by
      have := full.1
      omega)
  refine (leads_hashTx (v := v) (h := r 4 + -136#64) (tx := tx) (allow := false)
    (message := Codec.encode tx.body) env ?sink ?fresh ?body (by simp [put]) rfl
    short).bind fun t done => ?_
  case sink =>
    refine ⟨?klink, ?kdf, ?ksstack, ?kstream, ?ktarget, ?kobject, ?kone, ?ktwo, ?kthree⟩
    case klink =>
      unfold Canonical
      simp only [↓readPut]
      x_fact
      decide
    case kdf => x_fact
    case ksstack =>
      simp only [↓readPut]
      change Owned (reads p) (writes p) 16 (r 4 + -208#64 - 4312#64, 4320)
      rw [show r 4 + -208#64 - 4312#64 = r 4 - 4520#64 by bv_omega]
      x_side
    case kstream => x_side
    case ktarget =>
      simp only [↓readPut]
      x_fact
      exact lane
    case kobject => x_side
    case kone => x_side
    case ktwo => x_side
    case kthree => x_side
  case fresh =>
    have made : Buffered heap (r 4 + -136#64) [] := prior
    exact buffered_across made (rs := [(r 4 - 208#64, 40)]) (by region) (by region)
  case body => exact body
  obtain ⟨pc, w, g, m1, fs1⟩ := t
  obtain ⟨at_, top, kept, tls, dir, more, hashed⟩ := done
  dsimp only at at_ top kept tls dir more hashed
  have kq : Keeps saved q _ := ‹_›
  have back : pc = 8540793#64 := by
    rw [at_]
    simp only [↓readPut]
    x_fact
  subst back tls
  have w3 : w 3 = r 4 + -136#64 := (kept 3 (by decide)).trans (kq 3 (by decide))
  have w4 : w 4 = r 4 + -200#64 :=
    top.trans (show r 4 + -208#64 + 8#64 = r 4 + -200#64 by bv_omega)
  have w5 : w 5 = r 7 := (kept 5 (by decide)).trans (kq 5 (by decide))
  have w12 : w 12 = r 4 + -168#64 := (kept 12 (by decide)).trans rfl
  have after := silent (changes_parts more (qs := [(r 4 - 4520#64, 4520)]) fun a mem =>
    ⟨_, List.mem_singleton_self _, by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl
      · change Part (r 4 + -208#64 - 4312#64, 4312) (r 4 - 4520#64, 4520)
        rw [show r 4 + -208#64 - 4312#64 = r 4 - 4520#64 + 0#64 by bv_omega]
        region
      · region⟩)
  have low := changes_parts more (qs := [(r 4 - 4520#64, 4488)]) fun a mem =>
    ⟨_, List.mem_singleton_self _, by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl
      · change Part (r 4 + -208#64 - 4312#64, 4312) (r 4 - 4520#64, 4488)
        rw [show r 4 + -208#64 - 4312#64 = r 4 - 4520#64 + 0#64 by bv_omega]
        region
      · region⟩
  have code1 := code.frozen after
  have env1 := env.frozen after
  have code' := code1 .computeTxid
  x_run code'
  x_call leads_hasherFinalize env1.hash.cover env1.hash.hasher (site := by site) (al := 1)
    (prior := buffered_across hashed (rs := [(r 4 - 208#64, 72)]) (by region) (by away))
    with q2 heap2 changes2 digest
  have code' := code1 .computeTxid
  x_run code'
  x_call leads_hasherReset env1.hash.cover env1.hash.hasher (site := by site)
    with q3 heap3 changes3 fresh
  obtain ⟨fresh, same⟩ := fresh
  have zero : q3 0 = r 4 + -136#64 := same.trans rfl
  have length : (Sha256.sha256 (Codec.encode tx.body)).length = 32 := Sha256.sha256_length _
  generalize round : Sha256.sha256 (Codec.encode tx.body) = d at digest length
  have code' := code1 .computeTxid
  x_run code'
  have text : Spells (r 4 + 18446744073709551448#64) d
      (storeLE 8 heap3 (r 4 + 18446744073709551408#64) 8540842#64) :=
    spells_across digest (rs := [(r 4 - 4520#64, 4352), (r 4 - 136#64, 104)]) (by region)
      length (by region)
  x_call leads_hasherWrite env1.hash.cover env1.hash.hasher (site := by site) (al := 1) (n := 32)
    (prior := buffered_across fresh (rs := [(r 4 - 208#64, 8)]) (by region) (by away))
    (text := by exact text) (length := by exact length) (small := by decide)
    with q4 heap4 changes4 written
  obtain ⟨written, same⟩ := written
  have zero : q4 0 = r 4 + -136#64 := same.trans rfl
  have code' := code1 .computeTxid
  x_run code'
  x_call leads_hasherFinalize env1.hash.cover env1.hash.hasher (site := by site) (al := 1)
    (prior := buffered_across written (rs := [(r 4 - 208#64, 8)]) (by region) (by away))
    with q5 heap5 changes5 final
  have saved : readLE m1 (r 4 + -32#64) 8 = v := by
    rw [← slot]
    x_fact
  have code' := code1 .computeTxid
  x_run code'
  x_run code'
  x_return
  refine ⟨trivial, ?_⟩
  have copy : Copy heap5 (storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 heap5 (r 7)
      (readLE heap5 (r 4 + -168#64) 8)) (r 7 + 8#64) (readLE heap5 (r 4 + -160#64) 8))
      (r 7 + 16#64) (readLE heap5 (r 4 + -152#64) 8)) (r 7 + 24#64)
      (readLE heap5 (r 4 + -144#64) 8)) (r 7) (r 4 + -168#64) 32 := by
    refine copy_eight (copy_eight (copy_eight (copy_eight copy_zero ?_) ?_) ?_) ?_
    all_goals
      try rw [show (BitVec.ofNat 64 0 : Word) = 0#64 from rfl, BitVec.add_zero, BitVec.add_zero]
      x_fact <;> rfl
  intro i lt
  have size : tx.txid.bytes.length = 32 := tx.txid.length_val
  have spelled : tx.txid.bytes = Sha256.sha256 ([] ++ d) := by
    rw [List.nil_append, ← round]
    rfl
  have again : Spells (r 4 + -168#64) tx.txid.bytes heap5 := spelled ▸ final
  exact (copy i (by omega)).trans (again i lt)

set_option maxRecDepth 65536 in
/-- The half of `CTransaction::ComputeWitnessHash` for a transaction with witness data
stores the witness id of the transaction RSI at RDI. -/
theorem leads_computeWtxidRest (env : HashEnv p lib fs v m) (code : Linked p CoreParseAMD64.image m)
    (link : Canonical (readLE m (r 4) 8)) (df : Forward r)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 4520#64, 4528))
    (dst : Owned (reads p) (writes p) 1 (r 7, 32)) (gap : Apart (r 4 - 4520#64, 4528) (r 7, 32))
    (body : BodyAt (user p) (r 6) tx m) (short : (Codec.encode tx).length < 2 ^ 32) :
    Leads p lib ⟨coreAMD64ComputeWtxidRestBase, r, f, m, fs⟩
      (Returned saved ⟨coreAMD64ComputeWtxidRestBase, r, f, m, fs⟩
        [(r 4 - 4520#64, 4520), (r 7, 32)]
        fun q heap => q 0 = r 7 ∧ Spells (r 7) tx.wtxid.bytes heap) := by
  have ⟨host, known, hash, _⟩ := env
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have ⟨shown, fixed⟩ := body.object
  have object : Shown (reads p) 8 (r 6, 57) := shown
  have apart : Apart (r 4 - 4520#64, 4528) (r 6, 57) :=
    apart_fixed fixed stack.write Part.refl Part.refl
  have code' := code .computeWtxidRest
  x_run code'
  x_clear heap changes zeros
  have code' := code .computeWtxidRest
  x_run code'
  x_call leads_hasher hash.cover hash.hasher (site := by site) with q heap changes prior
  have slot : readLE heap (r 4 + -32#64) 8 = v := by
    rw [← known.value]
    x_fact
  have code' := code .computeWtxidRest
  x_run code'
  have lane : (Lanes.apply (13136367, 0) (r 4 + -136, 0) Lanes.lowQ).2 = r 4 + -136#64 := rfl
  have silent {M N : Memory} (changes : Changes [(r 4 - 4520#64, 4520)] M N) :
      Frozen (user p) M N := by
    refine changes_frozen changes fun a mem => ?_
    simp only [List.mem_singleton] at mem
    subst mem
    have full : RV64.Span (writes p) (r 4 - 4520#64) 4528 := stack.write
    exact span_inside (a := r 4 - 4520#64) (n := 4520) full (by region) (by
      have := full.1
      omega)
  refine (leads_hashTx (v := v) (h := r 4 + -136#64) (tx := tx) (allow := true)
    (message := Codec.encode tx) env ?sink ?fresh ?body (by simp [put]) rfl
    short).bind fun t done => ?_
  case sink =>
    refine ⟨?klink, ?kdf, ?ksstack, ?kstream, ?ktarget, ?kobject, ?kone, ?ktwo, ?kthree⟩
    case klink =>
      unfold Canonical
      simp only [↓readPut]
      x_fact
      decide
    case kdf => x_fact
    case ksstack =>
      simp only [↓readPut]
      change Owned (reads p) (writes p) 16 (r 4 + -208#64 - 4312#64, 4320)
      rw [show r 4 + -208#64 - 4312#64 = r 4 - 4520#64 by bv_omega]
      x_side
    case kstream => x_side
    case ktarget =>
      simp only [↓readPut]
      x_fact
      exact lane
    case kobject => x_side
    case kone => x_side
    case ktwo => x_side
    case kthree => x_side
  case fresh =>
    have made : Buffered heap (r 4 + -136#64) [] := prior
    exact buffered_across made (rs := [(r 4 - 208#64, 40)]) (by region) (by region)
  case body => exact body
  obtain ⟨pc, w, g, m1, fs1⟩ := t
  obtain ⟨at_, top, kept, tls, dir, more, hashed⟩ := done
  dsimp only at at_ top kept tls dir more hashed
  have kq : Keeps saved q _ := ‹_›
  have back : pc = 8541032#64 := by
    rw [at_]
    simp only [↓readPut]
    x_fact
  subst back tls
  have w3 : w 3 = r 4 + -136#64 := (kept 3 (by decide)).trans (kq 3 (by decide))
  have w4 : w 4 = r 4 + -200#64 :=
    top.trans (show r 4 + -208#64 + 8#64 = r 4 + -200#64 by bv_omega)
  have w5 : w 5 = r 7 := (kept 5 (by decide)).trans (kq 5 (by decide))
  have w12 : w 12 = r 4 + -168#64 := (kept 12 (by decide)).trans rfl
  have after := silent (changes_parts more (qs := [(r 4 - 4520#64, 4520)]) fun a mem =>
    ⟨_, List.mem_singleton_self _, by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl
      · change Part (r 4 + -208#64 - 4312#64, 4312) (r 4 - 4520#64, 4520)
        rw [show r 4 + -208#64 - 4312#64 = r 4 - 4520#64 + 0#64 by bv_omega]
        region
      · region⟩)
  have low := changes_parts more (qs := [(r 4 - 4520#64, 4488)]) fun a mem =>
    ⟨_, List.mem_singleton_self _, by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl
      · change Part (r 4 + -208#64 - 4312#64, 4312) (r 4 - 4520#64, 4488)
        rw [show r 4 + -208#64 - 4312#64 = r 4 - 4520#64 + 0#64 by bv_omega]
        region
      · region⟩
  have code1 := code.frozen after
  have env1 := env.frozen after
  have code' := code1 .computeWtxidRest
  x_run code'
  x_call leads_hasherFinalize env1.hash.cover env1.hash.hasher (site := by site) (al := 1)
    (prior := buffered_across hashed (rs := [(r 4 - 208#64, 72)]) (by region) (by away))
    with q2 heap2 changes2 digest
  have code' := code1 .computeWtxidRest
  x_run code'
  x_call leads_hasherReset env1.hash.cover env1.hash.hasher (site := by site)
    with q3 heap3 changes3 fresh
  obtain ⟨fresh, same⟩ := fresh
  have zero : q3 0 = r 4 + -136#64 := same.trans rfl
  have length : (Sha256.sha256 (Codec.encode tx)).length = 32 := Sha256.sha256_length _
  generalize round : Sha256.sha256 (Codec.encode tx) = d at digest length
  have code' := code1 .computeWtxidRest
  x_run code'
  have text : Spells (r 4 + 18446744073709551448#64) d
      (storeLE 8 heap3 (r 4 + 18446744073709551408#64) 8541081#64) :=
    spells_across digest (rs := [(r 4 - 4520#64, 4352), (r 4 - 136#64, 104)]) (by region)
      length (by region)
  x_call leads_hasherWrite env1.hash.cover env1.hash.hasher (site := by site) (al := 1) (n := 32)
    (prior := buffered_across fresh (rs := [(r 4 - 208#64, 8)]) (by region) (by away))
    (text := by exact text) (length := by exact length) (small := by decide)
    with q4 heap4 changes4 written
  obtain ⟨written, same⟩ := written
  have zero : q4 0 = r 4 + -136#64 := same.trans rfl
  have code' := code1 .computeWtxidRest
  x_run code'
  x_call leads_hasherFinalize env1.hash.cover env1.hash.hasher (site := by site) (al := 1)
    (prior := buffered_across written (rs := [(r 4 - 208#64, 8)]) (by region) (by away))
    with q5 heap5 changes5 final
  have saved : readLE m1 (r 4 + -32#64) 8 = v := by
    rw [← slot]
    x_fact
  have code' := code1 .computeWtxidRest
  x_run code'
  x_run code'
  x_return
  refine ⟨trivial, ?_⟩
  have copy : Copy heap5 (storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 heap5 (r 7)
      (readLE heap5 (r 4 + -168#64) 8)) (r 7 + 8#64) (readLE heap5 (r 4 + -160#64) 8))
      (r 7 + 16#64) (readLE heap5 (r 4 + -152#64) 8)) (r 7 + 24#64)
      (readLE heap5 (r 4 + -144#64) 8)) (r 7) (r 4 + -168#64) 32 := by
    refine copy_eight (copy_eight (copy_eight (copy_eight copy_zero ?_) ?_) ?_) ?_
    all_goals
      try rw [show (BitVec.ofNat 64 0 : Word) = 0#64 from rfl, BitVec.add_zero, BitVec.add_zero]
      x_fact <;> rfl
  intro i lt
  have size : tx.wtxid.bytes.length = 32 := tx.wtxid.length_val
  have spelled : tx.wtxid.bytes = Sha256.sha256 ([] ++ d) := by
    rw [List.nil_append, ← round]
    rfl
  have again : Spells (r 4 + -168#64) tx.wtxid.bytes heap5 := spelled ▸ final
  exact (copy i (by omega)).trans (again i lt)

end BtcLean.Impl.ISA.X86.Parse
