import BtcLean.Impl.ISA.RV64.Parse.HashEnd

/-!
  # The start of the hash of a transaction in Core on RV64

  Checked claims:
  * `hashOpen`: the function saves the registers and hashes the version.
  * `hashPlain`: without witness data the inputs come next.
  * `hashMark`: with witness data the marker and the flag come next.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open Core.Sha (Buffered)
open Chain Wide

variable {p : Permissions} {lib : Library} {cell h : Word} {m heap : Memory}
  {r u : Nat → Word} {message left : List UInt8} {version : UInt32}

set_option maxRecDepth 65536 in
/-- The version. -/
theorem hashOpen (env : HashEnv p lib cell m) (sink : HashSink p r (r 11) h 4320 m)
    (short : message.length < 2 ^ 63) (fresh : Buffered m h [])
    (all : Codec.encode version ++ left = message)
    (given : Given p 8 (r 10, 56)) (value : readLE m (r 10 + 48#64) 4 =
      version.toBitVec.setWidth 64) :
    Leads p lib ⟨coreRV64HashTxBase, r, m⟩ fun t =>
      t.pc = coreRV64HashTxBase + 60#64 ∧ HashEndRegs r cell t.regs ∧ t.regs 8 = r 12 ∧
      Hashing p lib cell h r m message left t.mem ∧ Frozen p m t.mem := by
  have ⟨shown, fixed⟩ := given
  have ⟨link, stack, stream, target, object, one, two, three⟩ := sink
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, _, _, _⟩ := env.host
  have code' := env.code .hashTx
  rv_run code'
  refine leads_pause (known := fun heap =>
    (readLE heap (r 2 - 8#64) 8 = r 1 ∧ readLE heap (r 2 - 16#64) 8 = r 8 ∧
    readLE heap (r 2 - 24#64) 8 = r 9 ∧ readLE heap (r 2 - 32#64) 8 = r 18 ∧
    readLE heap (r 2 - 40#64) 8 = r 19 ∧ readLE heap (r 2 - 48#64) 8 = r 20 ∧
    readLE heap (r 2 - 56#64) 8 = r 21 ∧ readLE heap (r 2 - 64#64) 8 = r 22 ∧
    readLE heap (r 2 - 72#64) 8 = r 23 ∧ readLE heap (r 2 - 80#64) 8 = r 24 ∧
    readLE heap (r 2 - 88#64) 8 = r 25 ∧
    readLE heap (r 2 - 104#64) 8 = readLE heap cell 8) ∧
    Changes [(r 2 - 160#64, 160)] m heap ∧ HashEnv p lib cell heap ∧
    Frozen p m heap ∧
    readLE heap (r 2 - 140#64) 4 = version.toBitVec.setWidth 64)
    ⟨⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
      by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact⟩, by region,
      env, sink.silent (by region), by rv_fact; exact signed_word _⟩
    fun m1 ⟨saves, stores, env, quiet, value⟩ => ?_
  obtain ⟨s1, s8, s9, s18, s19, s20, s21, s22, s23, s24, s25, sg⟩ := saves
  have s : Hashing p lib cell h r m message (Codec.encode version ++ left) m1 :=
    ⟨env, s1, s8, s9, s18, s19, s20, s21, s22, s23, s24, s25, sg,
      ⟨[], all, buffered_across fresh stores (by region)⟩,
      by region⟩
  refine (Hashing.write (al := 4) (n := 4) sink short s (by rv_fact; decide) (by rv_fact)
    (by rv_fact) (by rv_fact) (encodeBitVecLE_length 4 _)
    (by rv_fact; exact spells_number (by rv_fact))
    (by rv_side) (by rv_side) (by rv_side)).bind fun t done => ?_
  obtain ⟨pc, w', m3⟩ := t
  obtain ⟨at_, held, s, frozen, -⟩ := done
  dsimp only at at_ held s frozen
  refine .done ⟨at_.trans (by simp only [↓readPut]; rfl), ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, s,
    quiet.trans frozen⟩ <;> dsimp only <;> rv_fact

set_option maxRecDepth 65536 in
/-- Without witness data the inputs come next. -/
theorem hashPlain {allow : Bool} (s : Hashing p lib cell h r m message left heap)
    (given : Given p 8 (r 10, 57)) (form : allow = false ∨ readLE heap (r 10 + 56#64) 1 = 0#64)
    (choice : u 8 = if allow then 1#64 else 0#64) (regs : HashEndRegs r cell u) :
    Leads p lib ⟨coreRV64HashTxBase + 60#64, u, heap⟩ fun t =>
      t.pc = coreRV64HashTxBase + 74#64 ∧ HashEndRegs r cell t.regs ∧ t.regs 18 = 0#64 ∧
      t.mem = heap := by
  have ⟨shown, fixed⟩ := given
  have ⟨u2, u9, u19, u23, kept⟩ := regs
  have code' := s.env.code .hashTx
  cases allow with
  | false =>
    rw [ite_eq_right (by decide)] at choice
    rv_run code' 74
    rv_run code' 74
    refine .done ⟨rfl, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, rfl⟩ <;> dsimp only <;> rv_fact
  | true =>
    rw [ite_eq_left rfl] at choice
    obtain form := form.resolve_left (by decide)
    rv_run code' 74
    rv_run code' 74
    refine .done ⟨rfl, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, rfl⟩ <;> dsimp only <;> rv_fact

set_option maxRecDepth 65536 in
/-- With witness data the marker and the flag come next. -/
theorem hashMark (sink : HashSink p r (r 11) h 4320 m) (short : message.length < 2 ^ 63)
    (s : Hashing p lib cell h r m message (0x00 :: 0x01 :: left) heap)
    (given : Given p 8 (r 10, 57)) (form : readLE heap (r 10 + 56#64) 1 = 1#64)
    (choice : u 8 = 1#64) (regs : HashEndRegs r cell u) :
    Leads p lib ⟨coreRV64HashTxBase + 60#64, u, heap⟩ fun t =>
      t.pc = coreRV64HashTxBase + 74#64 ∧ HashEndRegs r cell t.regs ∧ t.regs 18 = 1#64 ∧
      Hashing p lib cell h r m message left t.mem ∧ Frozen p heap t.mem := by
  have ⟨shown, fixed⟩ := given
  have ⟨link, stack, stream, target, object, one, two, three⟩ := sink
  have ⟨u2, u9, u19, u23, kept⟩ := regs
  have code' := s.env.code .hashTx
  rv_run code'
  rv_run code'
  rv_run code'
  refine leads_pause (known := fun out => Changes [(r 2 - 4320#64, 4216)] heap out)
    (by region) fun m1 stores => ?_
  have quiet := sink.quiet stores
  have s := s.stores sink stores
  refine (Hashing.compact (n := 0) (left := 0x01 :: left) sink short s (by rv_fact; decide)
    (by rv_fact) (by rv_fact) (by rv_fact) (by decide)).bind fun t done => ?_
  obtain ⟨pc, w, m2⟩ := t
  obtain ⟨at_, held, s, frozen, -⟩ := done
  dsimp only at at_ held s frozen
  obtain rfl : pc = coreRV64HashTxBase + 544#64 := at_.trans (by simp only [↓readPut]; rfl)
  have w2 : w 2 = r 2 - 160#64 := by rv_fact
  have w9 : w 9 = r 11 := by rv_fact
  have w19 : w 19 = r 10 := by rv_fact
  have w23 : w 23 = cell := by rv_fact
  have wk : Keeps [3, 4, 26, 27] w r := by rv_keeps
  clear held stores
  have quiet := quiet.trans frozen
  clear frozen
  have target' : readLE m2 (r 11 + 8#64) 8 = h := by
    have changed := s.changes
    rv_fact
  have code' := s.env.code .hashTx
  rv_run code'
  refine leads_pause (known := fun out => Changes [(r 2 - 4320#64, 4216)] m2 out ∧
    readLE out (r 2 - 145#64) 1 = 1#64) ⟨by region, by rv_fact; decide⟩ fun m3 ⟨stores, value⟩ => ?_
  have quiet := quiet.trans (sink.quiet stores)
  have s := s.stores sink stores
  refine (Hashing.write (al := 1) (n := 1) (input := [0x01]) sink short s (by rv_fact; decide)
    (by rv_fact) (by rv_fact) (by rv_fact) rfl
    (by rv_fact; exact spells_byte (x := 0x01) (by rv_fact; rfl))
    (by rv_side) (by rv_side) (by rv_side)).bind fun t done => ?_
  obtain ⟨pc, w', m4⟩ := t
  obtain ⟨at_, held, s, frozen, -⟩ := done
  dsimp only at at_ held s frozen
  obtain rfl : pc = coreRV64HashTxBase + 562#64 := at_.trans (by simp only [↓readPut]; rfl)
  have quiet := quiet.trans frozen
  have code' := s.env.code .hashTx
  rv_run code' 74
  refine .done ⟨rfl, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, s, quiet⟩ <;> dsimp only <;> rv_fact

end BtcLean.Impl.ISA.RV64.Parse
