import BtcLean.Impl.ISA.Core.ScriptPieces
import BtcLean.Impl.ISA.HeapScriptKeeps
import BtcLean.Impl.ISA.RV64.CoreLegacyCopy
import BtcLean.Impl.ISA.RV64.CoreNested

/-!
  # The script code in RV64 legacy signature hashing

  Checked claims:
  * The serializer writes the length without separators and then the script
    without separators, for every script.
  * It changes only the hash context, two locals and the stack below the
    frame.
-/

namespace BtcLean.Impl.ISA.RV64.CoreLegacy

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages (coreRV64GetOpBase)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Sighash (countCodeSeparators removeCodeSeparators opCodeSeparator
  serializeLegacyScriptCode)
open BtcLean.Serialize
open CoreSha (Service library saved)
open Core.Sha (Buffered)
open Eval.WitnessHash
open CoreSpend (Linked GuardSeen Calling CallSite)
open X86 (Counts.value Counts.add)

set_option maxRecDepth 65536

variable {p : Permissions} {sp cell guard script tx data gp tp back : Word} {base m heap : Memory}
  {g : Nat → Word} {t u : State} {i j pos start cnt : Nat} {ext : Bool}
  {code out head : List UInt8} {post : State → Prop}

/-- The locals that both loops change, and the stack below the frame. -/
def scanning : List (Word × Nat) := [below, (156#64, 4), (168#64, 8)]

/-- The ranges that the serializer changes. -/
def scripting : List (Word × Nat) := (mainAt, 104) :: scanning

/-- The fixed facts of the serializer while it reads the script. -/
structure Reading (p : Permissions) (sp cell guard script data : Word) (code : List UInt8)
    (ext : Bool) (m : Memory) : Prop where
  /-- All linked code is mapped. -/
  linked : Linked p m
  /-- The stack block may be used. -/
  env : Env p sp m
  /-- The stack guard and its table entry. -/
  seen : GuardSeen p m (sp - BitVec.ofNat 64 4096) (4096 + 832) cell guard
  /-- The script object is a caller object. -/
  obj : Script p sp m script data code
  /-- It is aligned. -/
  align : script.toNat % 8 = 0
  /-- The script is far below the size limit. -/
  small : code.length < 2 ^ 30
  /-- The script does not reach the end of the address space. -/
  ends : data.toNat + code.length < 2 ^ 64
  /-- The storage form of the object. -/
  form : Form m script data code.length ext

/-- The storage form survives every write in the stack block. -/
theorem Form.after {n : Nat} {os : List (Word × Nat)} (h : Form m script data n ext)
    (object : Foreign p sp script 32) (keep : Changes (spots sp os) m heap) (fit : Within os) :
    Form heap script data n ext :=
  ⟨((object.field 28 4 (by decide)).keep keep fit).trans h.size, h.inline,
    fun yes => ((object.head 8 (by decide)).keep keep fit).trans (h.external yes)⟩

/-- These facts survive every write in the stack block. -/
theorem Reading.after {os : List (Word × Nat)} (h : Reading p sp cell guard script data code ext m)
    (keep : Changes (spots sp os) m heap) (fit : Within os) :
    Reading p sp cell guard script data code ext heap := by
  have own : ∀ r ∈ spots sp os, Span p.writable r.1 r.2 := fun r mem => by
    obtain ⟨o, own, rfl⟩ := List.mem_map.mp mem
    exact h.env.store o.1 o.2 (fit o own)
  refine ⟨h.linked.changes keep own, h.env.within keep fit,
    h.seen.step keep (fun r mem => ?_) .refl,
    h.obj.after keep fit, h.align, h.small, h.ends, h.form.after h.obj.object keep fit⟩
  obtain ⟨o, mine, rfl⟩ := List.mem_map.mp mem
  exact CoreSpend.frame_part (depth := 4096) (size := 832) o.1 o.2 (by
    have := fit o mine
    rwa [show o.1 + BitVec.ofNat 64 4096 = o.1 - below.1 by
      rw [BitVec.sub_eq_add_neg]
      exact congrArg (o.1 + ·) (by decide)])

/-- The rest of the script behind the cursor. -/
theorem piece_bytes (obj : Script p sp m script data code) (inside : pos ≤ code.length) :
    ShaReply.argument m (data + word pos) (word (code.drop pos).length) = code.drop pos := by
  have small := obj.small
  have part := slice_part obj.bytes (q := pos) (n := code.length - pos) (by omega)
    (by omega)
  rw [List.length_drop, part]
  exact List.take_of_length_le (by rw [List.length_drop])

/-- One call of GetScriptOp from SignatureHash. -/
theorem readStep (rd : Reading p sp cell guard script data code ext m) (inside : pos ≤ code.length)
    (cursor : readLE m (sp + 168#64) 8 = data + word pos)
    (call : Calling sp g m coreRV64GetOpBase back u) (even : back.toNat % 2 = 0)
    (iter : u.regs 10 = sp + 168#64) (stop : u.regs 11 = data + word code.length)
    (dst : u.regs 12 = sp + 156#64) (null : u.regs 13 = 0) :
    ∃ v, CheckedTrace p u v ∧ CallSite sp g back v ∧ Changes (spots sp scanning) m v.mem ∧
      Core.ReadResult (code.drop pos) (data + word pos) (readLE v.mem (sp + 168#64) 8)
        (readLE v.mem (sp + 156#64) 4) (v.regs 10) := by
  have low : sp - BitVec.ofNat 64 4096 = sp + below.1 := below_eq sp
  have small := rd.small
  have ends := rd.ends
  have len : (code.drop pos).length = code.length - pos := List.length_drop
  have cut := rd.obj.payload.field pos (code.length - pos) (by omega)
  have value := Counts.value (n := pos) (by omega)
  obtain ⟨v, path, site, keep, result⟩ := CoreSpend.readToken (it := 168#64) (op := 156#64)
    (size := 832) (depth := 4096) (bytes := code.drop pos) (ptr := data + word pos)
    (by decide) (call.mem ▸ rd.linked) call even (stackRoom rd.env) (call.mem ▸ rd.seen) iter dst
    null (by rw [stop, len, BitVec.add_assoc, Counts.add, Nat.add_sub_cancel' inside])
    (by rw [call.mem]; exact cursor) (by rw [low, len]; exact cut.2) (by rw [len]; exact cut.1)
    (by omega) (by rw [BitVec.toNat_add, value]; omega)
    (by rw [call.mem]; exact piece_bytes rd.obj inside)
  rw [call.mem] at keep
  exact ⟨v, path, site, StackBlock.spots_cover keep (by decide), result⟩

/-- The registers of a call are the live registers after its return. -/
theorem Live.returned {r : Nat → Word} {site : Word} {v : State}
    (h : Live sp script tx gp tp i j r) (ret : CallSite sp r site v) :
    Live sp script tx gp tp i j v.regs := by
  refine h.same fun n mem => ?_
  simp only [steady, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | mem
  · exact ret.top.trans h.top.symm
  · exact ret.kept n (by
      simp only [saved, List.mem_cons, List.not_mem_nil, or_false]
      omega)

/-- The counting loop from any token boundary. -/
theorem countLoop (rd : Reading p sp cell guard script data code ext base)
    (pc : t.pc = here + countHead ext) (keep : Changes (spots sp scanning) base t.mem)
    (live : Live sp script tx gp tp i j t.regs) (r23 : t.regs 23 = 28) (r25 : t.regs 25 = data)
    (r26 : t.regs 26 = word cnt) (field : t.regs 15 = word (sizeOf ext code.length))
    (cursor : readLE t.mem (sp + 168#64) 8 = data + word pos) (inside : pos ≤ code.length)
    (few : cnt ≤ pos)
    (sum : cnt + countCodeSeparators (code.drop pos) = countCodeSeparators code) :
    ∃ tmp, Changes (spots sp scanning) base tmp ∧
      CheckedArrives p t (fun u => Call .count sp u.regs tmp (sp + mainAt) 460#64 u ∧
        Live sp script tx gp tp i j u.regs ∧ u.regs 25 = data ∧
        u.regs 11 = word (code.length - countCodeSeparators code)) := by
  induction left : code.length - pos using Nat.strongRecOn generalizing pos t cnt with
  | _ rem ih =>
  subst left
  obtain ⟨pc0, r, m⟩ := t
  dsimp only at *
  subst pc
  have now := rd.after keep (by decide)
  have small := now.small
  obtain ⟨u, path1, call, r10, r11, r12, r13⟩ :=
    countAsk now.env live now.obj now.align small now.form field
  obtain ⟨⟨pc2, r2, m2⟩, path2, site, step, result⟩ := readStep now inside cursor call
    (by unfold countBack; split <;> decide) r10 r11 r12 r13
  have path := path1.trans path2
  have keep2 := keep.trans step
  have after := now.after step (by decide)
  have live2 := live.returned site
  have k23 := (site.kept 23 (by decide)).trans r23
  have k25 := (site.kept 25 (by decide)).trans r25
  have k26 := (site.kept 26 (by decide)).trans r26
  obtain rfl := site.pc
  dsimp only at *
  unfold Core.ReadResult at result
  cases read : Scan.read (code.drop pos) with
  | none =>
    rw [read] at result
    obtain rfl : cnt = countCodeSeparators code := by
      rw [← sum, (Core.separators_none read).1, Nat.add_zero]
    obtain ⟨w, path3, last⟩ := countDone after.env live2 after.obj after.align small after.form
      k25 k26 (by omega) result.1
    exact ⟨m2, keep2, w, path.trans path3, last⟩
  | some pair =>
    obtain ⟨tok, rest⟩ := pair
    rw [read] at result
    obtain ⟨yes, name, moved⟩ := result
    obtain ⟨sum, inside, more⟩ := Core.count_step read sum
    obtain ⟨w, path3, pc3, mem3, live3, w23, w25, w26, w15⟩ := countMore after.env live2 after.obj
      after.align small after.form k23 k26 (by omega) yes name
    obtain ⟨tmp, change, z, path4, last⟩ := ih (code.length - (pos + tok.byteSize))
      (by omega) pc3 (mem3 ▸ keep2) live3 w23 (w25.trans k25) w26 w15
      (by rw [mem3, moved, BitVec.add_assoc, Counts.add]) inside (by split <;> omega) sum rfl
    exact ⟨tmp, change, z, (path.trans path3).trans path4, last⟩

/-- From the first byte of the serializer to the CompactSize writer. -/
theorem countScript (rd : Reading p sp cell guard script data code ext t.mem)
    (pc : t.pc = here + 358) (live : Live sp script tx gp tp i j t.regs) :
    ∃ tmp, Changes (spots sp scanning) t.mem tmp ∧
      CheckedArrives p t (fun u => Call .count sp u.regs tmp (sp + mainAt) 460#64 u ∧
        Live sp script tx gp tp i j u.regs ∧ u.regs 25 = data ∧
        u.regs 11 = word (code.length - countCodeSeparators code)) := by
  obtain ⟨pc0, r, m⟩ := t
  dsimp only at *
  subst pc
  obtain ⟨u, path, pc1, mem1, live1, r23, r25, r26, r15⟩ :=
    startSite rd.env live rd.obj rd.align rd.small rd.form
  have change : Changes (spots sp scanning) m u.mem := by
    rw [mem1]
    exact spotStore (r := (168#64, 8)) (by simp [scanning]) (by decide) _ _
  obtain ⟨tmp, more, v, path2, last⟩ := countLoop (pos := 0) (cnt := 0) rd pc1 change live1 r23
    r25 r26 r15 (by rw [mem1, Scan.read_eight]; exact (BitVec.add_zero _).symm) (Nat.zero_le _)
    le_rfl (Nat.zero_add _)
  exact ⟨tmp, more, v, path.trans path2, last⟩

/-- A piece of the script as the source of a write. -/
theorem piece_source (obj : Script p sp m script data code) {a b : Nat} (le : a ≤ b)
    (fit : b ≤ code.length) :
    (word (b - a)).toNat = b - a ∧ Foreign p sp (data + word a) (b - a) ∧
      ShaReply.argument m (data + word a) (word (b - a)) = Core.piece code a b := by
  have small := obj.small
  exact ⟨Counts.value (by omega), obj.payload.field a (b - a) (by omega),
    slice_part obj.bytes (by omega) (by omega)⟩

/-- The live registers after a service call. -/
theorem Live.served {r : Nat → Word} {rs : List (Word × Nat)} {off : Word} {v : State}
    (h : Live sp script tx gp tp i j r) (pt : Point sp m rs r off v) :
    Live sp script tx gp tp i j v.regs :=
  h.returned ⟨pt.pc, pt.top, pt.kept⟩

/-- The copying loop from any token boundary. -/
theorem copyLoop (rd : Reading p sp cell guard script data code ext base)
    (small : head.length + code.length < 2 ^ 63)
    (next : ∀ v, v.pc = here + 656 → Changes (spots sp scripting) base v.mem →
      Live sp script tx gp tp i j v.regs →
      Buffered v.mem (sp + mainAt) (head ++ removeCodeSeparators code) →
      Served p (library p) post v)
    (pc : t.pc = here + 492) (keep : Changes (spots sp scripting) base t.mem)
    (live : Live sp script tx gp tp i j t.regs) (r23 : t.regs 23 = 28)
    (r25 : t.regs 25 = data + word start)
    (cursor : readLE t.mem (sp + 168#64) 8 = data + word pos)
    (data_ : Buffered t.mem (sp + mainAt) (head ++ out))
    (cp : Core.Copying code out start pos) : Served p (library p) post t := by
  induction left : code.length - pos using Nat.strongRecOn generalizing pos start out t with
  | _ rem ih =>
  subst left
  obtain ⟨pc0, r, m⟩ := t
  dsimp only at *
  subst pc
  have now := rd.after keep (by decide)
  have short := now.small
  have order := cp.order
  have inside := cp.inside
  have room := cp.room
  obtain ⟨u, path1, call, r10, r11, r12, r13⟩ :=
    copyAsk now.env live now.obj now.align short now.form r23
  obtain ⟨⟨pc2, r2, m2⟩, path2, site, step, result⟩ := readStep now inside cursor call
    (by unfold copyBack; split <;> decide) r10 r11 r12 r13
  refine .code (path1.trans path2) ?_
  have keep2 := keep.trans (spots_mono step (fun _ => List.mem_cons_of_mem _))
  have after := now.after step (by decide)
  have live2 := live.returned site
  have k23 := (site.kept 23 (by decide)).trans r23
  have k25 := (site.kept 25 (by decide)).trans r25
  have data2 := data_.changes step (clearSpot sp mainAt 104 (by decide))
  obtain rfl := site.pc
  dsimp only at *
  have sub : ∀ q ∈ quiet, q ∈ scripting := by decide
  unfold Core.ReadResult at result
  cases read : Scan.read (code.drop pos) with
  | none =>
    rw [read] at result
    obtain ⟨no, -, moved⟩ := result
    obtain ⟨fit, whole⟩ := cp.last read
    rw [BitVec.add_assoc, Counts.add] at moved
    by_cases all : start = code.length
    · subst all
      obtain ⟨w, path3, pc3, mem3, live3⟩ :=
        copyEmpty after.env live2 after.obj after.align short after.form no k25
      exact .code path3 (next w pc3 (mem3 ▸ keep2) live3 (cp.done ▸ mem3 ▸ data2))
    · obtain ⟨w, path3, call3, live3, w11, w12⟩ := copyLast after.env live2 after.obj after.align
        short after.form no k25 (by omega) moved (by omega) fit
      refine .code path3 ?_
      obtain ⟨len, from_, bytes⟩ := piece_source after.obj (a := start) (by omega) fit
      refine serveWrite call3 after.env (by decide) w11 w12 data2 bytes (len.symm ▸ from_.1)
        (len.symm ▸ from_.2.clear (by decide)) ?_ fun z pt4 more => ?_
      · rw [List.length_append, Core.piece_length fit]
        omega
      · rw [List.append_assoc, whole] at more
        have keep4 := keep2.trans (spots_mono pt4.mem sub)
        have live4 := live3.served pt4
        obtain ⟨pc4, r4, m4⟩ := z
        obtain rfl : pc4 = _ := pt4.pc
        obtain ⟨y, path5, pc5, mem5, live5⟩ :=
          copyOut (rd.after keep4 (by decide)).env live4
        exact .code path5 (next y pc5 (mem5 ▸ keep4) live5 (mem5 ▸ more))
  | some pair =>
    obtain ⟨tok, rest⟩ := pair
    rw [read] at result
    obtain ⟨yes, name, moved⟩ := result
    by_cases sep : tok.opcode = opCodeSeparator
    · obtain ⟨skip, one⟩ := cp.skip read sep
      have beyond := skip.inside
      rw [BitVec.add_assoc, Counts.add, one] at moved
      obtain ⟨w, path3, call3, live3, w23, w11, w12⟩ := copySkip (ext := ext) after.env live2 yes
        (name.trans (by rw [sep]; rfl)) k25 moved (by omega) (by omega)
      refine .code path3 ?_
      rw [show pos + 1 - start - 1 = pos - start by omega] at w12
      obtain ⟨len, from_, bytes⟩ := piece_source after.obj (a := start) order inside
      refine serveWrite call3 after.env (by decide) w11 w12 data2 bytes (len.symm ▸ from_.1)
        (len.symm ▸ from_.2.clear (by decide)) ?_ fun z pt4 more => ?_
      · rw [List.length_append, Core.piece_length inside]
        omega
      · have keep4 := keep2.trans (spots_mono pt4.mem sub)
        have live4 := live3.served pt4
        have moved4 := (pt4.mem.read (clearSpot sp 168#64 8 (by decide))).trans moved
        have k4 := (pt4.kept 23 (by decide)).trans (w23.trans k23)
        obtain ⟨pc4, r4, m4⟩ := z
        obtain rfl : pc4 = _ := pt4.pc
        obtain ⟨y, path5, pc5, mem5, live5, y23, y25⟩ :=
          copyNext (rd.after keep4 (by decide)).env live4 moved4
        refine .code path5 (ih (code.length - (pos + 1)) (by omega) (out := out ++
          Core.piece code start pos) (start := pos + 1) (pos := pos + 1) pc5 (mem5 ▸ keep4) live5
          (y23.trans k4) y25 (mem5 ▸ moved4) ?_ skip rfl)
        rw [← List.append_assoc, mem5]
        exact more
    · have keepc := cp.keep read sep
      have more := (Core.separators_some read).2.1
      have inside := keepc.inside
      obtain ⟨w, path3, pc3, mem3, live3, w23, w25⟩ :=
        copyMore (ext := ext) after.env live2 yes sep name
      rw [BitVec.add_assoc, Counts.add] at moved
      exact .code path3 (ih (code.length - (pos + tok.byteSize)) (by omega) pc3 (mem3 ▸ keep2)
        live3 (w23.trans k23) (w25.trans k25) (mem3 ▸ moved) (mem3 ▸ data2) keepc rfl)

/-- The whole script code of the signed input. -/
theorem scriptCode (rd : Reading p sp cell guard script data code ext t.mem)
    (pc : t.pc = here + 358) (live : Live sp script tx gp tp i j t.regs)
    (data_ : Buffered t.mem (sp + mainAt) head) (small : head.length < 2 ^ 62)
    (next : ∀ v, v.pc = here + 656 → Changes (spots sp scripting) t.mem v.mem →
      Live sp script tx gp tp i j v.regs →
      Buffered v.mem (sp + mainAt) (head ++ serializeLegacyScriptCode code) →
      Served p (library p) post v) : Served p (library p) post t := by
  obtain ⟨tmp, change, u, path, call, live1, r25, r11⟩ := countScript rd pc live
  have short := rd.small
  have after := rd.after change (by decide)
  have nine := CompactSize.encode_length_le
    (UInt64.ofNat (code.length - countCodeSeparators code))
  refine .code path (serveCount call after.env (by decide) r11
    (data_.changes change (clearSpot sp mainAt 104 (by decide)))
    (input := CompactSize.encode (UInt64.ofNat (code.length - countCodeSeparators code)))
    rfl (by omega) fun v pt more => ?_)
  have keep := (spots_mono (qs := scripting) change (fun _ => List.mem_cons_of_mem _)).trans
    (spots_mono pt.mem (by decide))
  have live2 := live1.served pt
  have k25 := (pt.kept 25 (by decide)).trans r25
  obtain ⟨pc1, r1, m1⟩ := v
  obtain rfl : pc1 = _ := pt.pc
  dsimp only at *
  obtain ⟨w, path2, pc2, mem2, live3, w23, w25⟩ :=
    copyStart (rd.after keep (by decide)).env live2 k25
  have step : Changes (spots sp [(168#64, 8)]) m1 w.mem := by
    rw [mem2]
    exact spotStore (r := (168#64, 8)) (by simp) (by decide) _ _
  refine .code path2 (copyLoop (start := 0) (pos := 0) (out := [])
    (head := head ++ CompactSize.encode (UInt64.ofNat (code.length - countCodeSeparators code)))
    rd ?_ (fun z pcz chg lv all => next z pcz chg lv ?_) pc2
    (keep.trans (spots_mono step (by decide))) live3 w23 ?_ ?_ ?_ (.zero code))
  · rw [List.length_append]
    omega
  · rw [serializeLegacyScriptCode, ← List.append_assoc]
    exact all
  · exact w25.trans (BitVec.add_zero _).symm
  · rw [mem2, Scan.read_eight]
    exact (BitVec.add_zero _).symm
  · rw [List.append_nil]
    exact more.changes step (clearSpot sp mainAt 104 (by decide))

end BtcLean.Impl.ISA.RV64.CoreLegacy
