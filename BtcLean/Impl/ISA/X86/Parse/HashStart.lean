import BtcLean.Impl.ISA.X86.Parse.Hashing

/-!
  # The version and the marker of a transaction hash on x86-64

  Checked claims:
  * `hashStart`: the function gives the version to the hasher, and the marker
    and the flag of a transaction with witness data if the caller allows them.
-/

namespace BtcLean.Impl.ISA.X86.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.RV64.Chain (Spells buffered_across changes_copy changes_parts spells_number)
open BtcLean.Impl.ISA.RV64.Parse (BodyAt GuardIs spells_byte compact_one)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open Core.Sha (Buffered)
open CoreSha (Service)
open Chain Wide

/-- `SerializeTransaction` is between its pieces. RBX points to the stream, R12
points to the transaction and one local holds the flag for witness data. -/
structure HashBody (p : Permissions) (lib : Library) (fs v h q : Word) (r : Nat → Word) (l : Word)
    (m : Memory) (message left : List UInt8) (mark : Bool) (u : Nat → Word) (heap : Memory) :
    Prop where
  /-- The message and the saved registers. -/
  hashing : Hashing p lib fs v h r l m message left heap
  /-- The stack pointer. -/
  u4 : u 4 = r 4 - 136#64
  /-- The stream. -/
  u3 : u 3 = q
  /-- The transaction. -/
  u12 : u 12 = r 7
  /-- The direction flag. -/
  df : Forward u
  /-- The flag for witness data. -/
  flag : readLE heap (r 4 - 121#64) 1 = if mark then 1#64 else 0#64
  /-- Only writable bytes have changed. -/
  quiet : Frozen (user p) m heap

variable {p : Permissions} {lib : Library} {fs v q h l : Word} {m heap out : Memory}
  {r u : Nat → Word} {message left : List UInt8} {f : Flags} {tx : Tx} {mark allow : Bool}

/-- The function continues behind a call of the hasher. The stores before the
call are in the locals and below. -/
theorem HashBody.after {t : State} {m1 : Memory} {next : List UInt8} {w : Nat → Word}
    (s : HashBody p lib fs v h q r l m message left mark u heap)
    (sink : HashSink p r q h 4312 m) (stores : Changes [(r 4 - 4312#64, 4248)] heap m1)
    (flag : readLE m1 (r 4 - 121#64) 1 = if mark then 1#64 else 0#64)
    (done : Hashed p lib fs v h r l m message next w m1 t)
    (keeps : ∀ j ∈ [3, 5, 12, 13, 14, 15], w j = u j) :
    HashBody p lib fs v h q r l m message next mark t.regs t.mem ∧
      ∀ j ∈ [3, 5, 12, 13, 14, 15], t.regs j = u j := by
  obtain ⟨_, _, u4, kept, df, hashing, frozen, locals⟩ := done
  have same : ∀ j ∈ [3, 5, 12, 13, 14, 15], t.regs j = u j := fun j mem =>
    (kept j mem).trans (keeps j mem)
  have part := RV64.Chain.copy_slice (o := 15) (k := 1) locals (by omega)
  rw [show r 4 - 136#64 + BitVec.ofNat 64 15 = r 4 - 121#64 by bv_omega] at part
  have quiet := s.quiet.trans ((sink.silent (changes_parts stores (by
    simpa using (by region : Part (r 4 - 4312#64, 4248) (r 4 - 4312#64, 4320))))).trans frozen)
  exact ⟨⟨hashing, u4, (same 3 (by simp)).trans s.u3, (same 12 (by simp)).trans s.u12, df,
    (read_copied part).trans flag, quiet⟩, same⟩

set_option maxRecDepth 65536 in
/-- The version, and the marker with its flag. -/
theorem hashStart (env : HashEnv p lib fs v m) (sink : HashSink p r (r 6) h 4312 m)
    (fresh : Buffered m h []) (body : BodyAt (user p) (r 7) tx m)
    (choice : r 2 = if allow then 1#64 else 0#64) (short : message.length < 2 ^ 63)
    (all : Codec.encode tx.body.version ++
      ((if allow && tx.isSegWit then [0x00, 0x01] else []) ++ left) = message) :
    Leads p lib ⟨coreAMD64HashTxBase, r, f, m, fs⟩ fun t =>
      t.pc = coreAMD64HashTxBase + 88#64 ∧ t.fsBase = fs ∧
      HashBody p lib fs v h (r 6) r (readLE m (r 4) 8) m message left (allow && tx.isSegWit)
        t.regs t.mem := by
  have ⟨link, df, stack, stream, target, object, one, two, three⟩ := sink
  have stack : Owned (reads p) (writes p) 16 (r 4 - 4312#64, 4320) := stack
  have one : Apart (r 4 - 4312#64, 4320) (r 6 + 8#64, 8) := one
  have two : Apart (r 4 - 4312#64, 4320) (h, 104) := two
  have ⟨host, known, hash, code⟩ := env
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have ⟨shown, fixed⟩ := body.object
  have version := body.raw.version
  have object : Shown (reads p) 8 (r 7, 57) := shown
  have gap : Apart (r 4 - 4312#64, 4320) (r 7, 57) :=
    apart_fixed fixed stack.write Part.refl Part.refl
  have code' := code .hashTx
  x_run code'
  refine leads_pause (known := fun heap =>
    ReaderFrame r v (readLE m (r 4) 8) heap ∧
    Changes [(r 4 - 4312#64, 4312)] m heap ∧ HashEnv p lib fs v heap ∧ Frozen (user p) m heap ∧
    readLE heap (r 4 - 144#64) 8 = 8539918#64 ∧
    readLE heap (r 4 - 100#64) 4 = tx.body.version.toBitVec.setWidth 64 ∧
    BodyAt (user p) (r 7) tx heap)
    ⟨⟨by x_fact, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact, by
      rw [← known.value]
      x_fact⟩, by region, env, sink.silent (by region), by x_fact, by
      x_fact
      bv_decide, body⟩ fun m1 ⟨frame, changes, env, quiet, back, stored, body1⟩ => ?_
  have s : Hashing p lib fs v h r (readLE m (r 4) 8) m message
      (Codec.encode tx.body.version ++
        ((if allow && tx.isSegWit then [0x00, 0x01] else []) ++ left)) m1 :=
    ⟨env, frame, ⟨[], all, buffered_across fresh changes (by region)⟩, changes.mono (by simp)⟩
  refine (Hashing.write (al := 4) (n := 4) sink short s ?link (by x_fact) (by x_fact)
    (by x_fact) (by x_fact) (encodeBitVecLE_length 4 _) ?text ?src ?one ?two).bind
    fun t done => ?_
  case link =>
    simp only [↓readPut]
    rw [show r 4 + 18446744073709551472#64 = r 4 - 144#64 by bv_omega, back]
    unfold Canonical
    decide
  case text =>
    rw [show r 4 + 18446744073709551516#64 = r 4 - 100#64 by x_fact]
    exact spells_number (by x_fact)
  case src => x_side
  case one => x_side
  case two => x_side
  obtain ⟨pc, w, g1, m2, fs2⟩ := t
  obtain ⟨at_, tls, w4, kept, dir, s, frozen, locals⟩ := done
  dsimp only at at_ tls w4 kept dir s frozen locals
  have back2 : readLE m1 (r 4 + 18446744073709551472#64) 8 = 8539918#64 := by
    rw [show r 4 + 18446744073709551472#64 = r 4 - 144#64 by bv_omega]
    exact back
  simp only [↓readPut] at at_
  rw [back2] at at_
  subst at_ tls
  have w5 : w 5 = BitVec.setWidth 64 (BitVec.setWidth 32 (if allow = true then 1#64 else 0#64)) :=
    by rw [kept 5 (by simp)]; simp [put]
  have w12 : w 12 = r 7 := by rw [kept 12 (by simp)]; simp [put]
  have w3 : w 3 = r 6 := by rw [kept 3 (by simp)]; simp [put]
  have quiet := quiet.trans frozen
  have body2 := body1.frozen frozen
  have flagByte := body2.segwit
  have object2 := body2.object
  have code' := s.env.code .hashTx
  x_run code'
  have stores1 : Changes [(r 4 - 4312#64, 4248)] m2 (storeLE 1 m2 (r 4 + 18446744073709551495#64) 0)
    := by
    region
  have s1 := s.stores sink stores1
  have quiet1 : Frozen (user p) m (storeLE 1 m2 (r 4 + 18446744073709551495#64) 0) :=
    quiet.trans (sink.silent (changes_parts stores1 (by simpa using (by region :
      Part (r 4 - 4312#64, 4248) (r 4 - 4312#64, 4320)))))
  have u4 : w 4 = r 4 - 136#64 := by rw [w4]
  cases allow with
  | false =>
    refine leads_branch (fun _ => ?_) fun no => absurd (by decide) no
    exact .done ⟨rfl, rfl, ⟨by simpa using s1, u4, w3, w12, dir, by x_fact; simp, quiet1⟩⟩
  | true =>
    refine leads_branch (fun no => absurd no (by decide)) fun _ => ?_
    x_run code'
    cases segwit : tx.isSegWit with
    | false =>
      refine leads_branch (fun _ => ?_) fun no => absurd (by simp) no
      x_run code' 88
      exact .done ⟨rfl, rfl, ⟨by simpa [segwit] using s1, u4, w3, w12, dir,
        by x_fact; simp, quiet1⟩⟩
    | true =>
      refine leads_branch (fun no => absurd no (by simp)) fun _ => ?_
      x_run code'
      refine leads_pause (known := fun heap => Changes [(r 4 - 4312#64, 4248)] m2 heap ∧
        readLE heap (r 4 - 121#64) 1 = 0#64 ∧ readLE heap (r 4 - 144#64) 8 = 8540606#64)
        ⟨by region, by x_fact; rfl, by x_fact⟩ fun m3 ⟨stores2, flag2, back3⟩ => ?_
      have s2 := s.stores sink stores2
      have quiet2 := quiet.trans (sink.silent (changes_parts stores2 (by simpa using (by region :
        Part (r 4 - 4312#64, 4248) (r 4 - 4312#64, 4320)))))
      replace s2 : Hashing p lib fs2 v h r (readLE m (r 4) 8) m message
          (CompactSize.encode (UInt64.ofNat 0) ++ (0x01 :: left)) m3 := by
        rw [show CompactSize.encode (UInt64.ofNat 0) = [0x00] from compact_one (by decide)]
        simpa [segwit] using s2
      refine (Hashing.compact (n := 0) sink short s2 ?link (by x_fact) (by x_fact) (by x_fact)
        (by x_fact) (by decide)).bind fun t done => ?_
      case link =>
        simp only [↓readPut]
        rw [show r 4 + 18446744073709551472#64 = r 4 - 144#64 by bv_omega, back3]
        unfold Canonical
        decide
      obtain ⟨pc, w', g2, m4, fs4⟩ := t
      obtain ⟨at_, tls, w4', kept', dir', s3, frozen', -⟩ := done
      dsimp only at at_ tls w4' kept' dir' s3 frozen'
      simp only [↓readPut] at at_
      rw [show r 4 + 18446744073709551472#64 = r 4 - 144#64 by bv_omega, back3] at at_
      subst at_ tls
      have w3' : w' 3 = r 6 := by rw [kept' 3 (by simp)]; simp [put, w3]
      have w12' : w' 12 = r 7 := by rw [kept' 12 (by simp)]; simp [put, w12]
      have code' := s3.env.code .hashTx
      x_run code'
      refine leads_pause (known := fun heap => Changes [(r 4 - 4312#64, 4248)] m4 heap ∧
        readLE heap (r 4 - 105#64) 1 = 1#64 ∧ readLE heap (r 4 - 144#64) 8 = 8540630#64)
        ⟨by region, by x_fact; rfl, by x_fact⟩ fun m5 ⟨stores3, byte, back5⟩ => ?_
      have s4 := s3.stores sink stores3
      have quiet3 := quiet2.trans (frozen'.trans (sink.silent (changes_parts stores3 (by
        simpa using (by region : Part (r 4 - 4312#64, 4248) (r 4 - 4312#64, 4320))))))
      have target4 : readLE m4 (r 6 + 8#64) 8 = h := by
        have changed := s3.changes
        x_fact
      replace s4 : Hashing p lib fs4 v h r (readLE m (r 4) 8) m message ([0x01] ++ left) m5 := s4
      refine (Hashing.write (al := 1) (n := 1) sink short s4 ?link (by x_fact) (by x_fact)
        ?object (by x_fact) rfl ?text ?src ?one ?two).bind fun t done => ?_
      case link =>
        simp only [↓readPut]
        rw [show r 4 + 18446744073709551472#64 = r 4 - 144#64 by bv_omega, back5]
        unfold Canonical
        decide
      case object =>
        simp only [↓readPut]
        exact target4
      case text =>
        rw [show r 4 + 18446744073709551511#64 = r 4 - 105#64 by bv_omega]
        exact spells_byte (x := 0x01) (by x_fact; rfl)
      case src => x_side
      case one => x_side
      case two => x_side
      obtain ⟨pc, w'', g3, m6, fs6⟩ := t
      obtain ⟨at_, tls, w4'', kept'', dir'', s5, frozen'', -⟩ := done
      dsimp only at at_ tls w4'' kept'' dir'' s5 frozen''
      simp only [↓readPut] at at_
      rw [show r 4 + 18446744073709551472#64 = r 4 - 144#64 by bv_omega, back5] at at_
      subst at_ tls
      have w3'' : w'' 3 = r 6 := by rw [kept'' 3 (by simp)]; simp [put, w3']
      have w12'' : w'' 12 = r 7 := by rw [kept'' 12 (by simp)]; simp [put, w12']
      have code' := s5.env.code .hashTx
      x_run code' 88
      have stores4 : Changes [(r 4 - 4312#64, 4248)] m6
          (storeLE 1 m6 (r 4 + 18446744073709551495#64) 1) := by region
      have s6 := s5.stores sink stores4
      exact .done ⟨rfl, rfl, ⟨by simpa [segwit] using s6, by x_fact, by x_fact, by x_fact, dir'',
        by x_fact; rfl, quiet3.trans (frozen''.trans (sink.silent (changes_parts stores4 (by
          simpa using (by region : Part (r 4 - 4312#64, 4248) (r 4 - 4312#64, 4320))))))⟩⟩




end BtcLean.Impl.ISA.X86.Parse
