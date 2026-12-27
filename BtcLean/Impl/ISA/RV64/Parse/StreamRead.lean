import BtcLean.Impl.ISA.BlockImages.CoreParseRV64
import BtcLean.Impl.ISA.RV64.Chain.RowWords
import BtcLean.Impl.ISA.RV64.Parse.Parsed

/-!
  # Reading bytes from the stream in Core on RV64

  `DataStream::read` copies the next bytes to the caller. It throws if the
  stream has too few bytes.

  Checked claims:
  * `leads_streamRead`: the copied bytes are the first ones of the stream, and
    the function throws exactly if there are too few.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open CoreSha (saved)
open Chain Wide

/-- The first `n` bytes and the others. -/
def takeBytes (n : Nat) (bs : List UInt8) : Option (List UInt8 × List UInt8) :=
  if n ≤ bs.length then some (bs.take n, bs.drop n) else none

variable {n : Nat} {bs xs rest : List UInt8}

/-- What a successful read says about the bytes. -/
theorem takeBytes_some (h : takeBytes n bs = some (xs, rest)) :
    n ≤ bs.length ∧ xs = bs.take n ∧ rest = bs.drop n := by
  unfold takeBytes at h
  split_ifs at h with enough
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  exact ⟨enough, h.1.symm, h.2.symm⟩

/-- A failed read. -/
theorem takeBytes_none (h : takeBytes n bs = none) : bs.length < n := by
  unfold takeBytes at h
  split_ifs at h with enough
  exact Nat.not_le.mp enough

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {cell kind a b d : Word}
  {size : Nat} {m : Memory} {r : Nat → Word}

set_option maxRecDepth 65536 in
/-- `DataStream::read` with the stream `a` in A0, the destination `d` in A1 and
the number of bytes in A2. -/
theorem leads_streamRead (host : Host p lib cell m) (fail : FailHost p H lib kind m)
    (code : Linked p CoreParseRV64.image m) (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 4176#64, 4176))
    (stackTaken : H.Owned m (r 2 - 4176#64) 4176) (feed : StreamAt p H a b size bs m)
    (r10 : r 10 = a) (r11 : r 11 = d) (count : r 12 = BitVec.ofNat 64 n) (small : n < 2 ^ 64)
    (dst : Owned p.readable p.writable 1 (d, n)) (dstTaken : H.Owned m d n)
    (one : Apart (r 2 - 4176#64, 4176) (a, 32)) (two : Apart (r 2 - 4176#64, 4176) (b, size))
    (three : Apart (r 2 - 4176#64, 4176) (d, n)) (four : Apart (d, n) (a, 32))
    (five : Apart (d, n) (b, size)) (room : Room H m (failRoom + 1)) :
    Leads p lib ⟨coreRV64StreamReadBase, r, m⟩
      (Parsed H 0 ⟨coreRV64StreamReadBase, r, m⟩ a b size
        [(a, 32), (d, n), (r 2 - 4176#64, 4176)] bs (takeBytes n bs)
        fun xs _ heap => Spells d xs heap) := by
  subst r10 r11
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, _⟩ := host
  have ⟨⟨object, data, off, limit⟩, objectTaken, dataTaken, pos, fit, first, last, next,
    spells⟩ := feed
  have own : ∀ q ∈ [(r 10, 32), (r 11, n), (r 2 - 4176#64, 4176)], H.Owned m q.1 q.2 := by
    simpa using ⟨objectTaken, dstTaken, stackTaken⟩
  have code' := code .streamRead
  rv_run code'
  refine leads_branch (fun h => ?_) fun h => ?_
  · obtain rfl : n = 0 := ofNat_zero small h
    rv_run code'
    rv_run code'
    refine parsed_back link rfl (by simp only [↓readPut]) (by rv_keeps) (rest := bs)
      (by simp [takeBytes]) (le_refl _) ((Since.changes (by region) own).less (by omega))
      (feed.since (.changes (S := [(r 2 - 4176#64, 4176)]) (by region) (by simpa)) (by simpa)
        (by simpa)) .nil
  · unfold streamLimit at limit
    rv_run code'
    refine leads_branch (fun h => ?_) fun wide => ?_
    · have none : takeBytes n bs = none := ite_eq_right (by bv_omega)
      rv_fail .streamRead using code fail from stackTaken, room
      exact .inr ⟨none, thrown⟩
    · rv_run code'
      rw [add_sub_cancel_word]
      refine leads_branch (fun h => ?_) fun h => ?_
      · have none : takeBytes n bs = none := ite_eq_right (by bv_omega)
        rv_fail .streamRead using code fail from stackTaken, room
        exact .inr ⟨none, thrown⟩
      · have enough : n ≤ bs.length := by bv_omega
        have src : Shown p.readable 1 (b + BitVec.ofNat 64 pos, n) := shown_slice data (by omega)
        have offStack : Apart (r 2 - 4176#64, 4176) (b + BitVec.ofNat 64 pos, n) :=
          two.mono_right (part_slice (by omega))
        have offDst : Apart (r 11, n) (b + BitVec.ofNat 64 pos, n) :=
          five.mono_right (part_slice (by omega))
        rv_run code'
        rv_call (leads_copy (n := n) bytes) with q m2 changes ⟨_, copied⟩
        have all : Changes [(r 10, 32), (r 11, n), (r 2 - 4176#64, 4176)] m m2 := by region
        have arrived : Copy m m2 (r 11) (b + BitVec.ofNat 64 pos) n := copy_trans copied
          (changes_copy (rs := [(r 2 - 4176#64, 4176)]) (by region) (by simpa using offStack))
        have finish {u : Nat → Word} {heap : Memory} {k : Nat}
            (stores : Changes [(r 10, 32)] m2 heap) (top : u 2 = r 2) (kept : Keeps saved u r)
            (first : readLE heap (r 10) 8 = b)
            (last : readLE heap (r 10 + 8#64) 8 = b + BitVec.ofNat 64 (k + (bs.length - n)))
            (next : readLE heap (r 10 + 24#64) 8 = BitVec.ofNat 64 k)
            (place : k = pos + n ∨ k = 0 ∧ bs.length = n) :
            Leads p lib ⟨r 1 &&& 18446744073709551614#64, u, heap⟩
              (Parsed H 0 ⟨coreRV64StreamReadBase, r, m⟩ (r 10) b size
                [(r 10, 32), (r 11, n), (r 2 - 4176#64, 4176)] bs (takeBytes n bs)
                fun xs _ heap => Spells (r 11) xs heap) := by
          have since := (Since.changes (H := H) (all.trans (changes_parts stores
            (by simpa using .inl .refl))) own).less (d := cost 0 bs (bs.drop n)) (Nat.zero_le _)
          have block : Copy m heap b b size := changes_copy (rs :=
            [(r 10, 32), (r 11, n), (r 2 - 4176#64, 4176)])
            (all.trans (changes_parts stores (by simpa using .inl .refl)))
            (by simpa using ⟨off, five, two⟩)
          refine parsed_back link rfl top kept (ite_eq_left enough) (by simp) since
            (StreamBlock.advance ⟨object, data, off, limit⟩ spells fit enough block
              (since.owned objectTaken) (since.owned dataTaken) first last next place) ?_
          exact (spells.take n).copied (copy_keep arrived stores (by simpa using four.symm))
            (by simp)
        have code' := code .streamRead
        rv_run code'
        rw [add_sub_cancel_word]
        refine leads_branch (fun h => ?_) fun h => ?_
        · have full : bs.length = n := by bv_omega
          rv_run code'
          refine leads_branch (fun empty => ?_) fun _ => ?_
          · bv_omega
          · rv_run code'
            rv_run code'
            refine finish (k := 0) ?_ ?_ ?_ ?_ ?_ ?_ (.inr ⟨rfl, full⟩) <;> try rv_fact
            simp [full]
        · rv_run code'
          rv_run code'
          refine finish (k := pos + n) ?_ ?_ ?_ ?_ ?_ ?_ (.inl rfl) <;> try rv_fact
          · rw [show pos + n + (bs.length - n) = pos + bs.length by omega]
          · rw [BitVec.ofNat_add]

end BtcLean.Impl.ISA.RV64.Parse
