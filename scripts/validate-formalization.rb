#!/usr/bin/env ruby
# frozen_string_literal: true

require "yaml"

path = ARGV.fetch(0, "formalization.yaml")
text = File.binread(path).force_encoding(Encoding::UTF_8)
abort "#{path}: invalid UTF-8" unless text.valid_encoding?
abort "#{path}: contains a TEMPLATE placeholder" if text.include?("TEMPLATE")

document = YAML.safe_load(text, permitted_classes: [], permitted_symbols: [], aliases: false)
abort "#{path}: expected one top-level mapping" unless document.is_a?(Hash)
abort "#{path}: expected formalization.yaml v0.4" unless document["version"] == "v0.4"

project = document.fetch("project")
abort "#{path}: project.name is required" unless project["name"].is_a?(String) && !project["name"].strip.empty?
abort "#{path}: project.description is required" unless project["description"].is_a?(String) && !project["description"].strip.empty?
abort "#{path}: project.license must be MIT" unless project["license"] == "MIT"
abort "#{path}: project.authors is required" unless project["authors"].is_a?(Array) && !project["authors"].empty?
maintainers = project["responsible_maintainers"]
abort "#{path}: responsible maintainers are required" unless maintainers.is_a?(Array) && !maintainers.empty?

substantive = document.dig("repository", "substantive_formalization")
abort "#{path}: substantive formalization is required" unless substantive.is_a?(Hash)
abort "#{path}: wrong substantive repository" unless substantive["id"] == "DiarHaidary/nelson-nguyen-sparse-fock"
revision = substantive["revision"]
abort "#{path}: substantive revision must be a full lowercase SHA" unless revision.is_a?(String) && revision.match?(/\A[0-9a-f]{40}\z/)

classification = document.fetch("classification")
abort "#{path}: arXiv classification is required" unless classification["arxiv"].is_a?(Array) && !classification["arxiv"].empty?

sources = document.fetch("sources")
abort "#{path}: sources must be nonempty" unless sources.is_a?(Array) && !sources.empty?
allowed_relationships = %w[formalizes adapts independently-proves background other]
allowed_types = ["paper", "book", "web discussion", "folklore", "original-proof", "other"]
sources.each_with_index do |source, index|
  abort "#{path}: source #{index} needs a title" unless source["title"].is_a?(String) && !source["title"].strip.empty?
  abort "#{path}: source #{index} has an invalid relationship" unless allowed_relationships.include?(source["relationship"])
  abort "#{path}: source #{index} has an invalid type" if source.key?("type") && !allowed_types.include?(source["type"])
end

methods = document.dig("automation", "methods")
abort "#{path}: automation.methods must be nonempty" unless methods.is_a?(Array) && !methods.empty?
abort "#{path}: review.status is required" unless document.dig("review", "status").is_a?(String)

puts "#{path}: local Palomar metadata checks passed"
