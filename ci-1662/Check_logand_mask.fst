module Check_logand_mask

open Core_models
open Spec.Intrinsics

let check_u8 (a: u8)
  : Lemma (logand a (sub #U8 (mk_int #U8 (pow2 4)) (mk_int #U8 1)) == mk_int #U8 (v a % pow2 4)) =
  logand_mask_lemma_forall #U8

let check_i8 (a: i8)
  : Lemma (logand a (sub #I8 (mk_int #I8 (pow2 6)) (mk_int #I8 1)) == mk_int #I8 (v a % pow2 6)) =
  logand_mask_lemma_forall #I8